-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.EulerInduction
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeNorm
public import TruthMines.Core.NumberTheory.Automorphic.RankOne
import Mathlib.Analysis.Complex.Polynomial.Basic
import TruthMines.Core.NumberTheory.Arith.Artin.Line
import TruthMines.Core.NumberTheory.Arith.Artin.Pairing
import TruthMines.Core.NumberTheory.Arith.CFT.FrobMatch
import TruthMines.Core.NumberTheory.Arith.Local.Frob
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Place.Unramified
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Unramified Hecke automorphic induction and its Galois-orbit fiber

For the `gln-automorphic` foundation track (Stage 3: prime-degree cyclic and quadratic automorphic
induction), this module extends `Automorphic.SatakeParameter` and
`Automorphic.SatakeParameter.ofUnramifiedHecke` across arbitrary number-field extensions using
`Arith.CFT.Hecke` and `Arith.Artin.above`:

1. **All-degree unramified Hecke automorphic induction (`SatakeParameter.induceUnramifiedHecke`)**:
   For any extension of number fields `e : F ≤ L` (`F, L : IntermediateField ℚ ℂ`), any finite-order
   Hecke character `ψ : Arith.CFT.Hecke L`, and any finite place `v : Arith.FinPlace F` unramified
   in `L / F` (`∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L`) at every extension
   `w ∈ Artin.above e v` of which `ψ` is unramified, `SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ`
   constructs the rank-`[L : F]` Satake parameter whose inverse local Euler polynomial factors as
   `∏ w ∈ Artin.above e v, (ofUnramifiedHecke ψ w _).eulerPolynomial.comp (X ^ w.relF (inc e))`
   (matching in shape the Artin local-induction factorization formula `Artin.localPoly_ind`) and
   whose local denominator satisfies
   `(induceUnramifiedHecke e ψ v hdeg hψ).eulerDen v s = ∏ w ∈ Artin.above e v, ψ.eulerDen w s`.
2. **Galois invariance and unconditional automorphic-induction fiber equivalence**:
   For any finite Galois extension `e : F ≤ L` (including quadratic extensions `[L : F] = 2` and
   prime-degree cyclic extensions `[L : F] = p`), `induceUnramifiedHecke` is invariant under
   `ψ ↦ ψ.baseChange σ.toRingHom` for every `σ : Gal(L/F)`. Conversely, combining global Artin
   reciprocity (`CFT.Full`), topological Chebotarev density at degree-one places
   (`Local.FrobeniusDensity`), and compact-group Artin character pairing (`Artin.pairing`,
   `CFT.Char.pair_toArtin`), equality of induced Satake parameters above all but finitely many
   rational primes (`∀ᶠ p : Nat.Primes in cofinite`) holds if and only if
   `∃ σ : Gal(L/F), ψ₂ = ψ₁.baseChange σ.toRingHom` (`induceUnramifiedHecke_eventually_eq_iff`).

**Scope boundary.** Automorphic induction and its `Gal(L/F)`-orbit fiber are formalized here at the
level of local unramified `SatakeParameter` families induced from finite-order `Arith.CFT.Hecke`
characters (distinct from the base-change character-twist fiber); this module does not construct
global cuspidal `GL_n(𝔸_F)` representations or prove the Satake isomorphism.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Filter Topology NumberField Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical Local

/-! ### Section 1: Canonical `f`-th root Satake factors and all-degree `induceUnramifiedHecke` -/

namespace SatakeParameter

/-- Canonical multiset of the `f` nonzero complex `f`-th roots of `c : ℂˣ`, constructed from
Mathlib's `Polynomial.nthRoots f (c : ℂ)`. -/
def nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) : Multiset ℂˣ :=
  (Polynomial.nthRoots f (c : ℂ)).pmap Units.mk0 fun _ hr => by
    rintro rfl
    exact c.ne_zero (by simpa [zero_pow hf.ne'] using ((Polynomial.mem_nthRoots hf).mp hr).symm)

@[simp] theorem card_nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) :
    (nthRootMultiset c f hf).card = f := by
  unfold nthRootMultiset Polynomial.nthRoots
  rw [Multiset.card_pmap, ← (IsAlgClosed.splits (X ^ f - C (c : ℂ))).natDegree_eq_card_roots,
    natDegree_X_pow_sub_C]

theorem prod_one_sub_nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) :
    ((nthRootMultiset c f hf).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod =
      1 - C (c : ℂ) * X ^ f := by
  have hmonic : (X ^ f - C (c : ℂ)).Monic := monic_X_pow_sub_C (c : ℂ) hf.ne'
  have hcards : (Polynomial.nthRoots f (c : ℂ)).card = (X ^ f - C (c : ℂ)).natDegree :=
    (IsAlgClosed.splits (X ^ f - C (c : ℂ))).natDegree_eq_card_roots.symm
  have hfac : ((Polynomial.nthRoots f (c : ℂ)).map fun r : ℂ => X - C r).prod =
      X ^ f - C (c : ℂ) :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcards
  have hmap :
      (nthRootMultiset c f hf).map (fun α : ℂˣ => 1 - C (α : ℂ) * X) =
        (Polynomial.nthRoots f (c : ℂ)).map (fun r : ℂ => 1 - C r * X) := by
    have haux : ∀ (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0),
        (s.pmap Units.mk0 hs).map (fun α : ℂˣ => (1 - C (α : ℂ) * X : Polynomial ℂ)) =
          s.map (fun r : ℂ => (1 - C r * X : Polynomial ℂ)) := by
      intro s
      refine Multiset.induction_on s (fun _ => rfl) fun a t ih hs => ?_
      simp [ih]
    exact haux _ _
  rw [hmap]
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [eval_multiset_prod]
    simp [zero_pow hf.ne']
  · rw [eval_multiset_prod, Multiset.map_map]
    have hstep :
        ((Polynomial.nthRoots f (c : ℂ)).map ((eval z) ∘ fun r : ℂ => 1 - C r * X)) =
          (Polynomial.nthRoots f (c : ℂ)).map (fun r : ℂ => z * eval z⁻¹ (X - C r)) := by
      refine Multiset.map_congr rfl fun r _ => ?_
      simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z r]
    have hev_prod :
        ((Polynomial.nthRoots f (c : ℂ)).map (fun r : ℂ => eval z⁻¹ (X - C r))).prod =
          eval z⁻¹ (X ^ f - C (c : ℂ)) := by
      conv_rhs => rw [← hfac, eval_multiset_prod, Multiset.map_map]
      rfl
    rw [hstep, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcards, natDegree_X_pow_sub_C, hev_prod]
    simp only [eval_sub, eval_pow, eval_X, eval_C, inv_pow]
    rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero f hz), mul_comm (z ^ f) (c : ℂ)]
    simp

/-- Local unramified Satake parameter of degree `[L : F]` attached to an unramified Hecke character
`ψ : CFT.Hecke L` at an unramified base place `v : FinPlace F` of `e : F ≤ L` such that `ψ` is
unramified at every place `w ∈ Artin.above e v`. -/
def induceUnramifiedHecke {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w) :
    letI := incAlg e
    SatakeParameter (Module.finrank F L) :=
  letI := incAlg e
  ⟨(Artin.above e v).attach.val.bind fun w =>
      nthRootMultiset
        (Units.mk0 (ψ.euler w.1 : ℂ) (by exact_mod_cast (ψ.euler_ne_zero.mpr (hψ w.1 w.2))))
        (w.1.relF (inc e))
        (FinPlace.relF_pos (inc e) w.1), by
    rw [Multiset.card_bind]
    change ∑ w ∈ (Artin.above e v).attach, (nthRootMultiset _ _ _).card = Module.finrank F L
    have hsum :
        (∑ w ∈ (Artin.above e v).attach,
            (nthRootMultiset
              (Units.mk0 (ψ.euler w.1 : ℂ)
                (by exact_mod_cast (ψ.euler_ne_zero.mpr (hψ w.1 w.2))))
              (w.1.relF (inc e))
              (FinPlace.relF_pos (inc e) w.1)).card) =
          ∑ w ∈ (Artin.above e v).attach, w.1.relF (inc e) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      exact card_nthRootMultiset _ _ _
    rw [hsum, Finset.sum_attach (Artin.above e v) (fun w => w.relF (inc e))]
    exact hdeg⟩

/-- The inverse local Euler polynomial of `induceUnramifiedHecke` factors across places `w ∣ v` as
`∏_{w ∣ v} (1 - ψ(ϖ_w) X^{f(w/v)})`. -/
theorem eulerPolynomial_induceUnramifiedHecke
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w) :
    (induceUnramifiedHecke e ψ v hdeg hψ).eulerPolynomial =
      ∏ w ∈ Artin.above e v, (1 - C (ψ.euler w : ℂ) * X ^ w.relF (inc e)) := by
  let := incAlg e
  unfold eulerPolynomial eigenvalues induceUnramifiedHecke
  dsimp only
  rw [Multiset.map_bind, Multiset.prod_bind]
  change (∏ w ∈ (Artin.above e v).attach,
      ((nthRootMultiset
        (Units.mk0 (ψ.euler w.1 : ℂ) (by exact_mod_cast (ψ.euler_ne_zero.mpr (hψ w.1 w.2))))
        (w.1.relF (inc e))
        (FinPlace.relF_pos (inc e) w.1)).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) = _
  have hcongr :
      (∏ w ∈ (Artin.above e v).attach,
        ((nthRootMultiset
          (Units.mk0 (ψ.euler w.1 : ℂ) (by exact_mod_cast (ψ.euler_ne_zero.mpr (hψ w.1 w.2))))
          (w.1.relF (inc e))
          (FinPlace.relF_pos (inc e) w.1)).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) =
        ∏ w ∈ (Artin.above e v).attach, (1 - C (ψ.euler w.1 : ℂ) * X ^ w.1.relF (inc e)) := by
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [prod_one_sub_nthRootMultiset
      (Units.mk0 (ψ.euler w.1 : ℂ) (by exact_mod_cast (ψ.euler_ne_zero.mpr (hψ w.1 w.2))))
      (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1)]
    rfl
  rw [hcongr]
  exact Finset.prod_attach (Artin.above e v) (fun w => 1 - C (ψ.euler w : ℂ) * X ^ w.relF (inc e))

/-- Compatibility with `SatakeParameter.ofUnramifiedHecke` in product-and-composition form
(agreeing in shape with the Artin local-induction factorization formula `Artin.localPoly_ind`):
each place `w ∣ v` contributes `(ofUnramifiedHecke ψ w _).eulerPolynomial.comp (X ^ f(w/v))`. -/
theorem eulerPolynomial_induceUnramifiedHecke_eq_comp_rankOne
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w) :
    (induceUnramifiedHecke e ψ v hdeg hψ).eulerPolynomial =
      ∏ w ∈ (Artin.above e v).attach,
        ((ofUnramifiedHecke ψ w.1 (hψ w.1 w.2)).eulerPolynomial).comp
          (X ^ w.1.relF (inc e)) := by
  let := incAlg e
  rw [eulerPolynomial_induceUnramifiedHecke,
    ← Finset.prod_attach (Artin.above e v) (fun w => 1 - C (ψ.euler w : ℂ) * X ^ w.relF (inc e))]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [eulerPolynomial, ofUnramifiedHecke, eigenvalues]

/-- Local automorphic-induction `L`-factor identity:
`L_v(s, AI_{L/F}(ψ))⁻¹ = ∏_{w ∣ v} L_w(s, ψ)⁻¹`. -/
theorem eulerDen_induceUnramifiedHecke
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w) (s : ℂ) :
    (induceUnramifiedHecke e ψ v hdeg hψ).eulerDen v s =
      ∏ w ∈ Artin.above e v, ψ.eulerDen w s := by
  let := incAlg e
  unfold eulerDen
  rw [eulerPolynomial_induceUnramifiedHecke, eval_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, CFT.Hecke.eulerDen]
  rw [FinPlace.absNorm_relF ((Artin.mem_above e v).mp hw),
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end SatakeParameter

/-! ### Section 2: Uniqueness of `SatakeParameter` from `eulerPolynomial` and Galois invariance -/

namespace SatakeParameter

private theorem eulerProd_eval_zero (m : Multiset ℂˣ) :
    ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).eval 0 = 1 := by
  rw [eval_multiset_prod]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, ih]
    simp

private theorem eulerProd_ne_zero (m : Multiset ℂˣ) :
    (m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod ≠ 0 := by
  intro h0
  have h1 := eulerProd_eval_zero m
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

private theorem roots_one_sub_C_mul_X (α : ℂˣ) :
    (1 - C (α : ℂ) * X).roots = {((α : ℂ)⁻¹)} := by
  have hfac : (1 - C (α : ℂ) * X : Polynomial ℂ) = C (-(α : ℂ)) * (X - C ((α : ℂ)⁻¹)) := by
    apply Polynomial.funext
    intro z
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    field_simp [hα]
    ring
  rw [hfac, roots_C_mul _ (neg_ne_zero.mpr α.ne_zero), roots_X_sub_C]

private theorem roots_eulerProd (m : Multiset ℂˣ) :
    ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).roots =
      m.map fun α : ℂˣ => ((α : ℂ)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
    have hne1 : (1 - C (a : ℂ) * X : Polynomial ℂ) ≠ 0 := by
      intro h0
      have h1 : (1 - C (a : ℂ) * X : Polynomial ℂ).eval 0 = 1 := by simp
      rw [h0, eval_zero] at h1
      exact zero_ne_one h1
    have hprod_ne : ((1 - C (a : ℂ) * X) * (s.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) ≠ 0 :=
      mul_ne_zero hne1 (eulerProd_ne_zero s)
    rw [roots_mul hprod_ne, roots_one_sub_C_mul_X a, ih, Multiset.singleton_add]

/-- Two rank-`n` Satake parameters have the same inverse local Euler polynomial if and only if they
are equal. -/
theorem eulerPolynomial_inj {n : ℕ} {a b : SatakeParameter n} :
    a.eulerPolynomial = b.eulerPolynomial ↔ a = b := by
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ rfl⟩
  have hr : a.eulerPolynomial.roots = b.eulerPolynomial.roots := congrArg Polynomial.roots h
  unfold eulerPolynomial eigenvalues at hr
  rw [roots_eulerProd, roots_eulerProd] at hr
  refine Multiset.map_injective (fun x y hxy => ?_) hr
  exact Units.ext (inv_injective hxy)

end SatakeParameter

section GaloisInvariance

/-- The Galois group `Gal(L/F)` permutes the finite places `Artin.above e v` lying over `v`. -/
theorem mem_above_smul {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (σ : letI := incAlg e; Gal(L/F)) (w : FinPlace L) :
    letI := incAlg e
    σ • w ∈ Artin.above e v ↔ w ∈ Artin.above e v := by
  let := incAlg e
  rw [Artin.mem_above, Artin.mem_above]
  change (σ • w).comap (algebraMap F L) = v ↔ w.comap (algebraMap F L) = v
  rw [FinPlace.comap_smul]

/-- Galois invariance of unramified Hecke automorphic induction: for every `σ : Gal(L/F)`,
`ψ` and `ψ.baseChange σ.toRingHom` have identical induced Satake parameters at every unramified
base place `v : FinPlace F`. -/
theorem SatakeParameter.induceUnramifiedHecke_baseChange_gal
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w)
    (σ : letI := incAlg e; Gal(L/F)) :
    letI := incAlg e
    SatakeParameter.induceUnramifiedHecke e (ψ.baseChange σ.toRingHom) v hdeg
        (fun w hw =>
          have hmem : w.comap σ.toRingHom ∈ Artin.above e v := by
            have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
            rw [← hsw]
            exact (mem_above_smul e v σ.symm w).mpr hw
          (hψ _ hmem).baseChange rfl) =
      SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ := by
  let := incAlg e
  rw [← SatakeParameter.eulerPolynomial_inj,
    SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    SatakeParameter.eulerPolynomial_induceUnramifiedHecke]
  refine Finset.prod_bij (fun w _ => w.comap σ.toRingHom) ?_ ?_ ?_ ?_
  · intro w hw
    have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
    rw [← hsw]
    exact (mem_above_smul e v σ.symm w).mpr hw
  · intro w₁ _ w₂ _ hEq
    have hcomp : ∀ u : FinPlace L, (u.comap σ.toRingHom).comap σ.symm.toRingHom = u :=
      FinPlace.comap_smul_self σ.symm
    calc
      w₁ = (w₁.comap σ.toRingHom).comap σ.symm.toRingHom := (hcomp w₁).symm
      _ = (w₂.comap σ.toRingHom).comap σ.symm.toRingHom := by rw [hEq]
      _ = w₂ := hcomp w₂
  · intro u hu
    exact ⟨σ • u, (mem_above_smul e v σ u).mpr hu, FinPlace.comap_smul_self σ u⟩
  · intro w hw
    have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
    have hmem : w.comap σ.toRingHom ∈ Artin.above e v := by
      rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw
    have heul : (ψ.baseChange σ.toRingHom).euler w = ψ.euler (w.comap σ.toRingHom) := by
      rw [(hψ _ hmem).euler_baseChange rfl, FinPlace.relF_equiv σ.toRingEquiv w, pow_one]
    have hrelF : w.relF (inc e) = (w.comap σ.toRingHom).relF (inc e) := by
      rw [← hsw]
      exact (FinPlace.relF_smul σ.symm w).symm
    rw [heul, hrelF]

end GaloisInvariance

/-! ### Section 3: Unconditional Galois-orbit fiber of unramified Hecke automorphic induction -/

section DescentFiber

private theorem coeff_zero_prod_one_sub_C_mul_X {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 0 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hsplit :
        (1 - C (a x) * X) * ∏ i ∈ t, (1 - C (a i) * X) =
          (∏ i ∈ t, (1 - C (a i) * X)) - C (a x) * ((∏ i ∈ t, (1 - C (a i) * X)) * X) := by
      ring
    rw [hsplit, coeff_sub, coeff_C_mul, coeff_mul_X_zero, mul_zero, sub_zero, ih]

/-- Linear coefficient of a finite product of inverse degree-one Euler factors `∏ (1 - a_i X)`. -/
theorem coeff_one_prod_one_sub_C_mul_X {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 1 = - ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit :
        (1 - C (a x) * X) * ∏ i ∈ t, (1 - C (a i) * X) =
          (∏ i ∈ t, (1 - C (a i) * X)) - C (a x) * ((∏ i ∈ t, (1 - C (a i) * X)) * X) := by
      ring
    rw [hsplit, coeff_sub, coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X,
      coeff_zero_prod_one_sub_C_mul_X, mul_one, ih]
    ring

/-- Character-orthogonality extraction on a compact topological group: if two finite sums of
continuous finite-order characters agree pointwise, every summand on the right occurs on the
left. -/
private theorem exists_char_eq_of_pointwise_sum_eq
    {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Fintype I] (α : I → CFT.Char G) (β : I → CFT.Char G) (i₀ : I)
    (hsum : ∀ g : G, ∑ i : I, (α i g : qbar) = ∑ i : I, (β i g : qbar)) :
    ∃ i : I, α i = β i₀ := by
  have hfun : (∑ i : I, (α i).toArtin.character) = ∑ i : I, (β i).toArtin.character := by
    ext g
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [CFT.Char.toArtin_character]
    exact_mod_cast hsum g
  have hpair_qbar := congrArg ((β i₀).toArtin.pairing) hfun
  simp only [map_sum, Artin.pairing_character] at hpair_qbar
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hpair_qbar
  have hpair :
      ∑ i : I, (β i₀).toArtin.pair (α i).toArtin =
        ∑ i : I, (β i₀).toArtin.pair (β i).toArtin :=
    Nat.cast_injective hpair_qbar
  have hrhs_pos : 0 < ∑ i : I, (β i₀).toArtin.pair (β i).toArtin := by
    have hle : (β i₀).toArtin.pair (β i₀).toArtin ≤
        ∑ i : I, (β i₀).toArtin.pair (β i).toArtin :=
      Finset.single_le_sum (f := fun i : I => (β i₀).toArtin.pair (β i).toArtin)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : (β i₀).toArtin.pair (β i₀).toArtin = 1 := by simp [CFT.Char.pair_toArtin]
    rw [h1] at hle
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  rw [← hpair] at hrhs_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrhs_pos.ne'
  rw [CFT.Char.pair_toArtin] at hi
  split_ifs at hi with heq
  · exact ⟨i, heq.symm⟩
  · exact (hi rfl).elim

/-- For any extension of number fields `e : F ≤ L` and any finite base place `v : FinPlace F`,
the relative local degrees `(Place.fin w).relDeg (inc e)` over `w ∈ Artin.above e v` sum to
`[L : F]`. -/
theorem above_relDeg_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F) :
    letI := incAlg e
    ∑ w ∈ Artin.above e v, (Place.fin w).relDeg (inc e) = Module.finrank F L := by
  let := incAlg e
  have hbij :
      ∑ w ∈ Artin.above e v, (Place.fin w).relDeg (inc e) =
        ∑ w : FinPlace.Above (inc e) v, (Place.fin w.1).relDeg (inc e) := by
    symm
    refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w _; exact (Artin.mem_above e v).mpr w.2
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (Artin.mem_above e v).mp hw⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hsum2 :
      ∑ w : FinPlace.Above (inc e) v, (Place.fin w.1).relDeg (inc e) =
        ∑ u : Place.Above (inc e) (Place.fin v), u.1.relDeg (inc e) :=
    (FinPlace.aboveEquiv (inc e) v).sum_comp fun u => u.1.relDeg (inc e)
  rw [hbij, hsum2]
  exact Place.sum_relDeg F L (Place.fin v)

/-- If every place `w` of `L` above `v` is absolutely unramified (`w.e = 1`), then the relative
residue degrees above `v` sum to `[L : F]`. -/
theorem above_unramified_relF_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hunram : ∀ w ∈ Artin.above e v, w.e = 1) :
    letI := incAlg e
    ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L := by
  let := incAlg e
  rw [← above_relDeg_sum e v]
  refine Finset.sum_congr rfl fun w hw => ?_
  have he := FinPlace.e_eq ((Artin.mem_above e v).mp hw)
  rw [hunram w hw] at he
  rw [FinPlace.relDeg_fin, Nat.eq_one_of_mul_eq_one_left he.symm, one_mul]

/-- Conversely, if the relative residue degrees above `v` sum to `[L : F]`, then every place
`w ∈ Artin.above e v` has relative ramification index `w.relE (inc e) = 1`. -/
theorem above_relE_eq_one_of_relF_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {w : FinPlace L} (hw : w ∈ Artin.above e v) :
    letI := incAlg e
    w.relE (inc e) = 1 := by
  let := incAlg e
  have hle : ∀ u ∈ Artin.above e v, u.relF (inc e) ≤ (Place.fin u).relDeg (inc e) := by
    intro u hu
    rw [FinPlace.relDeg_fin]
    have he := FinPlace.e_eq ((Artin.mem_above e v).mp hu)
    have hu_pos : 0 < u.e := u.e_pos
    rw [he] at hu_pos
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul hu_pos.ne'))
  have hEq := (Finset.sum_eq_sum_iff_of_le hle).mp (hdeg.trans (above_relDeg_sum e v).symm) w hw
  rw [FinPlace.relDeg_fin] at hEq
  exact Nat.mul_right_cancel (FinPlace.relF_pos (inc e) w)
    (by simpa only [one_mul] using hEq.symm)

private theorem sum_gal_euler_eq_of_degree_one
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ₁ ψ₂ : CFT.Hecke L) {w : FinPlace L} (hw_deg : w.deg = 1)
    (hunram_L : ∀ u ∈ Artin.above e (w.comap (inc e)), u.e = 1)
    (hψ₁ : ∀ u ∈ Artin.above e (w.comap (inc e)), ψ₁.Unramified u)
    (hψ₂ : ∀ u ∈ Artin.above e (w.comap (inc e)), ψ₂.Unramified u)
    (hEq :
      SatakeParameter.induceUnramifiedHecke e ψ₁ (w.comap (inc e))
          (above_unramified_relF_sum e _ hunram_L) hψ₁ =
        SatakeParameter.induceUnramifiedHecke e ψ₂ (w.comap (inc e))
          (above_unramified_relF_sum e _ hunram_L) hψ₂) :
    letI := incAlg e
    (∑ σ : Gal(L/F), (ψ₁.baseChange σ.toRingHom).euler w) =
      ∑ σ : Gal(L/F), (ψ₂.baseChange σ.toRingHom).euler w := by
  let := incAlg e
  let v := w.comap (inc e)
  have hpoly :
      (∏ u ∈ Artin.above e v, (1 - C (ψ₁.euler u : ℂ) * X ^ u.relF (inc e))) =
        ∏ u ∈ Artin.above e v, (1 - C (ψ₂.euler u : ℂ) * X ^ u.relF (inc e)) := by
    rw [← SatakeParameter.eulerPolynomial_induceUnramifiedHecke e ψ₁ v
        (above_unramified_relF_sum e v hunram_L) hψ₁,
      ← SatakeParameter.eulerPolynomial_induceUnramifiedHecke e ψ₂ v
        (above_unramified_relF_sum e v hunram_L) hψ₂, hEq]
  have hw_mem : w ∈ Artin.above e v := (Artin.mem_above e v).mpr rfl
  have hw_f1 : w.f = 1 := by
    have hd : w.e * w.f = 1 := hw_deg
    exact Nat.eq_one_of_mul_eq_one_left hd
  have hw_relF1 : w.relF (inc e) = 1 := by
    have hf := FinPlace.f_eq (i := inc e) (w := w) rfl
    rw [hw_f1] at hf
    exact Nat.eq_one_of_mul_eq_one_left hf.symm
  let Φ : Gal(L/F) → FinPlace L := fun σ => w.comap σ.toRingHom
  have hΦ_mem : ∀ σ : Gal(L/F), Φ σ ∈ Artin.above e v := fun σ => by
    have hsw : σ.symm • w = Φ σ := rfl
    rw [← hsw]
    exact (mem_above_smul e v σ.symm w).mpr hw_mem
  have hΦ_relF : ∀ σ : Gal(L/F), (Φ σ).relF (inc e) = 1 := fun σ => by
    have hsw : σ.symm • w = Φ σ := rfl
    rw [← hsw]
    exact (FinPlace.relF_smul σ.symm w).trans hw_relF1
  have hΦ_surj : ∀ u ∈ Artin.above e v, ∃ g : Gal(L/F), Φ g = u := by
    intro u hu_mem
    obtain ⟨g, hg⟩ := FinPlace.exists_smul ((Artin.mem_above e v).mp hu_mem)
    refine ⟨g, ?_⟩
    change w.comap (g : L →+* L) = u
    rw [← hg]
    exact FinPlace.comap_smul_self g u
  have hall_relF1 : ∀ u ∈ Artin.above e v, u.relF (inc e) = 1 := by
    intro u hu
    obtain ⟨g, rfl⟩ := hΦ_surj u hu
    exact hΦ_relF g
  have hcard_above : (Artin.above e v).card = Fintype.card Gal(L/F) := by
    have hdeg := above_unramified_relF_sum e v hunram_L
    have hones : ∑ u ∈ Artin.above e v, u.relF (inc e) = (Artin.above e v).card := by
      calc
        ∑ u ∈ Artin.above e v, u.relF (inc e)
            = ∑ _u ∈ Artin.above e v, (1 : ℕ) := Finset.sum_congr rfl fun u hu => hall_relF1 u hu
        _ = (Artin.above e v).card := by simp
    rw [← hones, hdeg, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F L]
  let Φ_sub : Gal(L/F) → {u // u ∈ Artin.above e v} := fun σ => ⟨Φ σ, hΦ_mem σ⟩
  have hΦ_bij : Function.Bijective Φ_sub := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨g, rfl⟩ := hΦ_surj u hu
      exact ⟨g, rfl⟩
    · rw [Fintype.card_coe, hcard_above]
  have hΦ_inj : Function.Injective Φ := fun a b hab => hΦ_bij.1 (Subtype.ext hab)
  have himg : Finset.univ.image Φ = Artin.above e v := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ hΦ_mem σ, hΦ_surj u⟩
  have hrewrite : ∀ ψ : CFT.Hecke L, (∀ u ∈ Artin.above e v, ψ.Unramified u) →
      (∏ u ∈ Artin.above e v, (1 - C (ψ.euler u : ℂ) * X ^ u.relF (inc e))) =
        ∏ σ : Gal(L/F), (1 - C (((ψ.baseChange σ.toRingHom).euler w : qbar) : ℂ) * X) := by
    intro ψ hψ
    rw [← himg, Finset.prod_image (fun a _ b _ hab => hΦ_inj hab)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hΦ_relF σ, pow_one]
    have heul : (ψ.baseChange σ.toRingHom).euler w = ψ.euler (Φ σ) := by
      rw [(hψ (Φ σ) (hΦ_mem σ)).euler_baseChange rfl, FinPlace.relF_equiv σ.toRingEquiv w, pow_one]
    rw [heul]
  rw [hrewrite ψ₁ hψ₁, hrewrite ψ₂ hψ₂] at hpoly
  have hcoeff := congrArg (fun p : Polynomial ℂ => - p.coeff 1) hpoly
  rw [coeff_one_prod_one_sub_C_mul_X, coeff_one_prod_one_sub_C_mul_X, neg_neg, neg_neg] at hcoeff
  apply (algebraMap qbar ℂ).injective
  rw [map_sum, map_sum]
  exact hcoeff

private theorem exists_perm_char_eq_of_pointwise_sum_eq_fin
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∀ {n : ℕ} (α β : Fin n → CFT.Char G),
      (∀ g : G, ∑ j : Fin n, (α j g : qbar) = ∑ j : Fin n, (β j g : qbar)) →
      ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, β j = α (π j)
  | 0, _, _, _ => ⟨Equiv.refl (Fin 0), fun j => Fin.elim0 j⟩
  | n + 1, α, β, hsum => by
      obtain ⟨i₀, hi₀⟩ := exists_char_eq_of_pointwise_sum_eq α β (Fin.last n) hsum
      let σ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ (Fin.last n)
      have hlast : α (σ₀ (Fin.last n)) = β (Fin.last n) := by
        dsimp only [σ₀]
        rw [Equiv.swap_apply_right]
        exact hi₀
      have hsum_init : ∀ g : G,
          ∑ j : Fin n, (α (σ₀ j.castSucc) g : qbar) =
            ∑ j : Fin n, (β j.castSucc g : qbar) := by
        intro g
        have htot :
            ∑ j : Fin (n + 1), (α (σ₀ j) g : qbar) =
              ∑ j : Fin (n + 1), (β j g : qbar) :=
          (Equiv.sum_comp σ₀ fun j => (α j g : qbar)).trans (hsum g)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast] at htot
        exact add_right_cancel htot
      obtain ⟨π₀, hπ₀⟩ :=
        exists_perm_char_eq_of_pointwise_sum_eq_fin
          (fun j : Fin n => α (σ₀ j.castSucc)) (fun j : Fin n => β j.castSucc) hsum_init
      let π₁ : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.lastCases (Fin.last n) (fun j => (π₀ j).castSucc)
          invFun := Fin.lastCases (Fin.last n) (fun j => (π₀.symm j).castSucc)
          left_inv := fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
          right_inv := fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k <;> simp }
      refine ⟨π₁.trans σ₀, fun k => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [π₁, hlast]
      · simpa [π₁] using hπ₀ j

private theorem exists_frobenius_in_common_ker
    {L : IntermediateField ℚ ℂ} [NumberField L] [Local.FrobeniusDensity]
    {ι_idx : Type*} [Finite ι_idx] (α β : ι_idx → CFT.GalChar L)
    {P : Nat.Primes → Prop} (hP : ∀ᶠ p : Nat.Primes in cofinite, P p) (τ : GK L) :
    ∃ (g : GK L) (p : Nat.Primes) (_ : P p) (ι : qbar →+* Local.Qpbar p),
      (∀ i : ι_idx, g * τ ∈ (α i).ker) ∧
      (∀ i : ι_idx, g * τ ∈ (β i).ker) ∧
      Local.localField L ι = ⊥ ∧
      Local.IsGeoFrobK L ι g := by
  let U : Subgroup (GK L) := (⨅ i : ι_idx, (α i).ker) ⊓ (⨅ i : ι_idx, (β i).ker)
  have hU_open : IsOpen (U : Set (GK L)) := by
    have hset : (U : Set (GK L)) =
        (⋂ i : ι_idx, ((α i).ker : Set (GK L))) ∩
          (⋂ i : ι_idx, ((β i).ker : Set (GK L))) := by
      ext g; simp [U]
    rw [hset]
    exact (isOpen_iInter_of_finite fun i => (α i).isOpen_ker).inter
      (isOpen_iInter_of_finite fun i => (β i).isOpen_ker)
  let W : Set (GK L) := {g : GK L | g * τ ∈ U}
  have hW_open : IsOpen W := by
    change IsOpen ((fun g : GK L => g * τ) ⁻¹' (U : Set (GK L)))
    exact hU_open.preimage (continuous_id.mul continuous_const)
  have hτ_mem : τ⁻¹ ∈ W := by
    show τ⁻¹ * τ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  obtain ⟨g, ⟨hgW, ⟨p, hpP, ι, hbot, hgFrob⟩⟩⟩ :=
    mem_closure_iff.mp (Local.FrobeniusDensity.dense L P hP τ⁻¹) W hW_open hτ_mem
  exact ⟨g, p, hpP, ι, Subgroup.mem_iInf.mp hgW.1, Subgroup.mem_iInf.mp hgW.2, hbot, hgFrob⟩

private theorem galChar_eval_eq_hecke_euler_of_isGeoFrobK
    {L : IntermediateField ℚ ℂ} [NumberField L] {p : Nat.Primes}
    (ι : qbar →+* Local.Qpbar p) {g τ : GK L} (hgFrob : Local.IsGeoFrobK L ι g)
    (χ : CFT.GalChar L) (φ : CFT.Hecke L)
    (hφ_unram : φ.Unramified (Local.finPlace L ι))
    (hfm : CFT.FrobMatch χ φ ι) (hker : g * τ ∈ χ.ker) :
    (χ τ : qbar) = φ.euler (Local.finPlace L ι) := by
  obtain ⟨s, hs, hgs⟩ := (Local.isGeoFrobK_iff L ι).mp hgFrob
  have hg_val : χ g = (φ.euler (Local.finPlace L ι))⁻¹ := hgs ▸ (hfm.at_frob hs)
  have hgτ : χ (g * τ) = 1 := hker
  rw [map_mul, hg_val] at hgτ
  have heul_ne : φ.euler (Local.finPlace L ι) ≠ 0 := φ.euler_ne_zero.mpr hφ_unram
  calc
    (χ τ : qbar) = (φ.euler (Local.finPlace L ι) * (φ.euler (Local.finPlace L ι))⁻¹) * χ τ := by
      rw [mul_inv_cancel₀ heul_ne, one_mul]
    _ = φ.euler (Local.finPlace L ι) * ((φ.euler (Local.finPlace L ι))⁻¹ * χ τ) := mul_assoc ..
    _ = φ.euler (Local.finPlace L ι) * 1 := by rw [hgτ]
    _ = φ.euler (Local.finPlace L ι) := mul_one _

/-- **Chebotarev–Reciprocity Permutation Identification for Finite-Order Hecke Families**:
for any finite index type `ι_idx` and any two families of finite-order Hecke characters
`ψ_fam, φ_fam : ι_idx → CFT.Hecke L`, if above all but finitely many rational primes every
degree-one place `w : FinPlace L` is unramified for all `ψ_fam i` and `φ_fam i` and satisfies
`∑ i : ι_idx, (ψ_fam i).euler w = ∑ i : ι_idx, (φ_fam i).euler w`, then `φ_fam` is a permutation
of `ψ_fam`. -/
theorem exists_perm_hecke_eq_of_eventually_degree_one_euler_sum_eq
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι_idx : Type*} [Fintype ι_idx] (ψ_fam φ_fam : ι_idx → CFT.Hecke L)
    (h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ w : FinPlace L, w.resPrime = p → w.deg = 1 →
        (∀ i : ι_idx, (ψ_fam i).Unramified w) ∧
        (∀ i : ι_idx, (φ_fam i).Unramified w) ∧
        (∑ i : ι_idx, (ψ_fam i).euler w) = ∑ i : ι_idx, (φ_fam i).euler w) :
    ∃ π : Equiv.Perm ι_idx, ∀ i : ι_idx, φ_fam i = ψ_fam (π i) := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  have : Local.FrobeniusDensity := Local.FrobeniusDensity.assemblyStep
  let α : ι_idx → CFT.GalChar L := fun i => (ψ_fam i).galois
  let β : ι_idx → CFT.GalChar L := fun i => (φ_fam i).galois
  have hmatch₁ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (i : ι_idx) (ι : qbar →+* Local.Qpbar p), CFT.FrobMatch (α i) (ψ_fam i) ι :=
    Filter.eventually_all.mpr fun i =>
      CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois (ψ_fam i))
  have hmatch₂ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (i : ι_idx) (ι : qbar →+* Local.Qpbar p), CFT.FrobMatch (β i) (φ_fam i) ι :=
    Filter.eventually_all.mpr fun i =>
      CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois (φ_fam i))
  let P : Nat.Primes → Prop := fun p =>
    (∀ (i : ι_idx) (ι : qbar →+* Local.Qpbar p), CFT.FrobMatch (α i) (ψ_fam i) ι) ∧
    (∀ (i : ι_idx) (ι : qbar →+* Local.Qpbar p), CFT.FrobMatch (β i) (φ_fam i) ι) ∧
    (∀ w : FinPlace L, w.resPrime = p → w.deg = 1 →
      (∀ i : ι_idx, (ψ_fam i).Unramified w) ∧
      (∀ i : ι_idx, (φ_fam i).Unramified w) ∧
      (∑ i : ι_idx, (ψ_fam i).euler w) = ∑ i : ι_idx, (φ_fam i).euler w)
  have hP : ∀ᶠ p : Nat.Primes in cofinite, P p := by
    filter_upwards [hmatch₁, hmatch₂, h] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hpointwise : ∀ τ : GK L,
      ∑ i : ι_idx, (α i τ : qbar) = ∑ i : ι_idx, (β i τ : qbar) := by
    intro τ
    obtain ⟨g, p, hpP, ι, hker₁, hker₂, hbot, hgFrob⟩ :=
      exists_frobenius_in_common_ker α β hP τ
    let w := Local.finPlace L ι
    have hw_p : w.resPrime = p := Subtype.ext (Local.resPrime_finPlace L ι)
    have hw_deg : w.deg = 1 := (Local.localField_eq_bot_iff L ι).mp hbot
    obtain ⟨h₁_w, h₂_w, hsum_eul⟩ := hpP.2.2 w hw_p hw_deg
    have hα_val : ∀ i : ι_idx, (α i τ : qbar) = (ψ_fam i).euler w := fun i =>
      galChar_eval_eq_hecke_euler_of_isGeoFrobK ι hgFrob (α i) (ψ_fam i) (h₁_w i)
        (hpP.1 i ι) (hker₁ i)
    have hβ_val : ∀ i : ι_idx, (β i τ : qbar) = (φ_fam i).euler w := fun i =>
      galChar_eval_eq_hecke_euler_of_isGeoFrobK ι hgFrob (β i) (φ_fam i) (h₂_w i)
        (hpP.2.1 i ι) (hker₂ i)
    simp_rw [hα_val, hβ_val]
    exact hsum_eul
  let eqv := Fintype.equivFin ι_idx
  have hpointwise_fin : ∀ τ : GK L,
      ∑ j : Fin (Fintype.card ι_idx), (α (eqv.symm j) τ : qbar) =
        ∑ j : Fin (Fintype.card ι_idx), (β (eqv.symm j) τ : qbar) := fun τ => by
    rw [eqv.symm.sum_comp (fun i => (α i τ : qbar)),
      eqv.symm.sum_comp (fun i => (β i τ : qbar)), hpointwise τ]
  obtain ⟨π_fin, hπ_fin⟩ :=
    exists_perm_char_eq_of_pointwise_sum_eq_fin (fun j => α (eqv.symm j))
      (fun j => β (eqv.symm j)) hpointwise_fin
  refine ⟨eqv.trans (π_fin.trans eqv.symm), fun i => CFT.heckeEquiv.symm.injective ?_⟩
  simpa [Equiv.trans_apply] using hπ_fin (eqv i)

/-- **Unconditional Galois Automorphic-Induction Fiber Theorem**
(Hecke-character case, at the level of unramified Satake parameters):
for any finite Galois extension `e : F ≤ L` and any finite-order Hecke characters
`ψ₁, ψ₂ : CFT.Hecke L`, if `ψ₁` and `ψ₂` induce the same unramified Satake parameters above all but
finitely many rational primes (`∀ᶠ p : Nat.Primes in cofinite`), then
`ψ₂ = ψ₁.baseChange σ.toRingHom` for some `σ : Gal(L/F)`. -/
theorem galois_orbit_of_induceUnramifiedHecke_eventually_eq
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ₁ ψ₂ : CFT.Hecke L)
    (heq :
      letI := incAlg e
      ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (v : FinPlace F), v.resPrime = p →
        ∀ (hdeg : ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
          (h₁ : ∀ w ∈ Artin.above e v, ψ₁.Unramified w)
          (h₂ : ∀ w ∈ Artin.above e v, ψ₂.Unramified w),
          SatakeParameter.induceUnramifiedHecke e ψ₁ v hdeg h₁ =
            SatakeParameter.induceUnramifiedHecke e ψ₂ v hdeg h₂) :
    letI := incAlg e
    ∃ σ : Gal(L/F), ψ₂ = ψ₁.baseChange σ.toRingHom := by
  let := incAlg e
  have hunram₁ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ ι : qbar →+* Local.Qpbar p, ψ₁.Unramified (Local.finPlace L ι) :=
    CFT.eventually_finPlace.mp ψ₁.eventually_unramified
  have hunram₂ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ ι : qbar →+* Local.Qpbar p, ψ₂.Unramified (Local.finPlace L ι) :=
    CFT.eventually_finPlace.mp ψ₂.eventually_unramified
  have hinert_L : ∀ᶠ p : Nat.Primes in cofinite, ∀ w : FinPlace L, w.resPrime = p → w.e = 1 := by
    filter_upwards [Local.eventually_inertia_le L] with p hp w hw
    obtain ⟨ι, hι⟩ := Local.pPlace_surjective L (p : ℕ) ⟨w, congrArg Subtype.val hw⟩
    have hfp : Local.finPlace L ι = w := congrArg Subtype.val hι
    rw [← hfp, ← Local.inertia_le_localGal_iff]
    exact hp ι
  have hunram₁_p : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ w : FinPlace L, w.resPrime = p → ψ₁.Unramified w := by
    filter_upwards [hunram₁] with p hp w hw
    obtain ⟨ι, hι⟩ := Local.pPlace_surjective L (p : ℕ) ⟨w, congrArg Subtype.val hw⟩
    have hfp : Local.finPlace L ι = w := congrArg Subtype.val hι
    rw [← hfp]
    exact hp ι
  have hunram₂_p : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ w : FinPlace L, w.resPrime = p → ψ₂.Unramified w := by
    filter_upwards [hunram₂] with p hp w hw
    obtain ⟨ι, hι⟩ := Local.pPlace_surjective L (p : ℕ) ⟨w, congrArg Subtype.val hw⟩
    have hfp : Local.finPlace L ι = w := congrArg Subtype.val hι
    rw [← hfp]
    exact hp ι
  have hev : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ w : FinPlace L, w.resPrime = p → w.deg = 1 →
        (∀ σ : Gal(L/F), (ψ₁.baseChange σ.toRingHom).Unramified w) ∧
        (∀ σ : Gal(L/F), (ψ₂.baseChange σ.toRingHom).Unramified w) ∧
        (∑ σ : Gal(L/F), (ψ₁.baseChange σ.toRingHom).euler w) =
          ∑ σ : Gal(L/F), (ψ₂.baseChange σ.toRingHom).euler w := by
    filter_upwards [hinert_L, hunram₁_p, hunram₂_p, heq] with p h1 h2 h3 h4 w hw_p hw_deg
    let v := w.comap (inc e)
    have hv_p : v.resPrime = p := by
      apply Subtype.ext
      rw [FinPlace.resPrime_comap (inc e), congrArg Subtype.val hw_p]
    have hunram_v : ∀ u ∈ Artin.above e v, u.e = 1 := fun u hu =>
      h1 u (Subtype.ext (by rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu,
        congrArg Subtype.val hv_p]))
    have h₁_v : ∀ u ∈ Artin.above e v, ψ₁.Unramified u := fun u hu =>
      h2 u (Subtype.ext (by rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu,
        congrArg Subtype.val hv_p]))
    have h₂_v : ∀ u ∈ Artin.above e v, ψ₂.Unramified u := fun u hu =>
      h3 u (Subtype.ext (by rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu,
        congrArg Subtype.val hv_p]))
    have hw_mem : w ∈ Artin.above e v := (Artin.mem_above e v).mpr rfl
    refine ⟨fun σ => ?_, fun σ => ?_,
      sum_gal_euler_eq_of_degree_one e ψ₁ ψ₂ hw_deg hunram_v h₁_v h₂_v
        (h4 v hv_p (above_unramified_relF_sum e v hunram_v) h₁_v h₂_v)⟩
    · have hm : w.comap σ.toRingHom ∈ Artin.above e v := by
        have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
        rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw_mem
      exact (h₁_v _ hm).baseChange rfl
    · have hm : w.comap σ.toRingHom ∈ Artin.above e v := by
        have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
        rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw_mem
      exact (h₂_v _ hm).baseChange rfl
  obtain ⟨π, hπ⟩ := exists_perm_hecke_eq_of_eventually_degree_one_euler_sum_eq
    (fun σ : Gal(L/F) => ψ₁.baseChange σ.toRingHom)
    (fun σ : Gal(L/F) => ψ₂.baseChange σ.toRingHom) hev
  have h1 := hπ (1 : Gal(L/F))
  have hid : (1 : Gal(L/F)).toRingHom = RingHom.id L := RingHom.ext fun _ => rfl
  rw [hid, CFT.Hecke.baseChange_id] at h1
  exact ⟨π 1, h1⟩

/-- **Unconditional Galois Automorphic-Induction Fiber Equivalence**:
for any finite Galois extension `e : F ≤ L` and any finite-order Hecke characters
`ψ₁, ψ₂ : CFT.Hecke L`, `ψ₁` and `ψ₂` induce the same rank-`[L : F]` Satake parameters above all
but finitely many rational primes (`∀ᶠ p : Nat.Primes in cofinite`) if and only if
`ψ₂ = ψ₁.baseChange σ.toRingHom` for some `σ : Gal(L/F)`. -/
theorem induceUnramifiedHecke_eventually_eq_iff
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ₁ ψ₂ : CFT.Hecke L) :
    letI := incAlg e
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (v : FinPlace F), v.resPrime = p →
        ∀ (hdeg : ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
          (h₁ : ∀ w ∈ Artin.above e v, ψ₁.Unramified w)
          (h₂ : ∀ w ∈ Artin.above e v, ψ₂.Unramified w),
          SatakeParameter.induceUnramifiedHecke e ψ₁ v hdeg h₁ =
            SatakeParameter.induceUnramifiedHecke e ψ₂ v hdeg h₂) ↔
      ∃ σ : Gal(L/F), ψ₂ = ψ₁.baseChange σ.toRingHom := by
  let := incAlg e
  constructor
  · exact galois_orbit_of_induceUnramifiedHecke_eventually_eq e ψ₁ ψ₂
  · rintro ⟨σ, rfl⟩
    refine Filter.Eventually.of_forall fun _p v _ hdeg h₁ _h₂ => ?_
    exact (SatakeParameter.induceUnramifiedHecke_baseChange_gal e ψ₁ v hdeg h₁ σ).symm

end DescentFiber

end TruthMines.Core.NumberTheory.Automorphic
