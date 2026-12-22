-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.EulerInduction
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeNorm
public import TruthMines.Core.NumberTheory.Automorphic.RankOne
import Mathlib.Analysis.Complex.Polynomial.Basic
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.CFT.FrobMatch
import TruthMines.Core.NumberTheory.Arith.Local.Frob
import TruthMines.Core.NumberTheory.Arith.Place.Unramified
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Unramified Hecke automorphic induction and Galois descent fibers

For the `gln-automorphic` foundation track (Stage 3: prime-degree cyclic and quadratic automorphic
induction and descent fibers), this module connects `Automorphic.SatakeParameter` and
`Automorphic.SatakeParameter.ofUnramifiedHecke` directly to `Arith.CFT.Hecke` and
`Arith.Artin.localPoly_ind`:

1. **All-degree unramified Hecke automorphic induction (`SatakeParameter.induceUnramifiedHecke`)**:
   For any extension of number fields `e : F ≤ L` (`F, L : IntermediateField ℚ ℂ`), any finite-order
   Hecke character `ψ : Arith.CFT.Hecke L`, and any finite place `v : Arith.FinPlace F` unramified
   in `L / F` (`∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L`) at every extension
   `w ∈ Artin.above e v` of which `ψ` is unramified, `SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ`
   constructs the rank-`[L : F]` Satake parameter whose inverse local Euler polynomial equals
   `∏ w ∈ Artin.above e v, (ofUnramifiedHecke ψ w _).eulerPolynomial.comp (X ^ w.relF (inc e))`
   (matching `Artin.localPoly_ind`) and whose local denominator satisfies
   `(induceUnramifiedHecke e ψ v hdeg hψ).eulerDen v s = ∏ w ∈ Artin.above e v, ψ.eulerDen w s`.
2. **Galois invariance and unconditional descent-fiber equivalence**:
   For any finite Galois extension `e : F ≤ L` (including quadratic extensions `[L : F] = 2` and
   prime-degree cyclic extensions `[L : F] = p`), `induceUnramifiedHecke` is invariant under
   `ψ ↦ ψ.baseChange σ.toRingHom` for every `σ : Gal(L/F)`. Conversely, combining global Artin
   reciprocity (`CFT.Full`), topological Chebotarev density at degree-one places
   (`Local.FrobeniusDensity`), and finite-group character orthogonality on the common open kernel
   quotient of `GK L`, equality of induced Satake parameters above all but finitely many rational
   primes (`∀ᶠ p : Nat.Primes in cofinite`) holds if and only if
   `∃ σ : Gal(L/F), ψ₂ = ψ₁.baseChange σ.toRingHom` (`induceUnramifiedHecke_eventually_eq_iff`).

**Scope boundary.** Automorphic induction and its Galois descent fiber are formalized here at the
level of local unramified `SatakeParameter` families induced from finite-order `Arith.CFT.Hecke`
characters; this module does not construct global cuspidal `GL_n(𝔸_F)` representations or prove the
Satake isomorphism.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Filter Topology NumberField Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical Local

/-! ### Section 1: Canonical `f`-th root Satake factors and all-degree `induceUnramifiedHecke` -/

namespace SatakeParameter

/-- Auxiliary monic polynomial `X ^ f - c` over `ℂ` cutting out the `f`-th roots of `c : ℂˣ`. -/
def nthRootPoly (c : ℂˣ) (f : ℕ) : Polynomial ℂ :=
  X ^ f - C (c : ℂ)

theorem nthRootPoly_monic (c : ℂˣ) {f : ℕ} (hf : 0 < f) :
    (nthRootPoly c f).Monic :=
  monic_X_pow_sub_C (c : ℂ) hf.ne'

theorem nthRootPoly_natDegree (c : ℂˣ) {f : ℕ} (hf : 0 < f) :
    (nthRootPoly c f).natDegree = f := by
  have _ := hf
  exact natDegree_X_pow_sub_C

theorem nthRootPoly_root_ne_zero (c : ℂˣ) {f : ℕ} (hf : 0 < f)
    {r : ℂ} (hr : r ∈ (nthRootPoly c f).roots) : r ≠ 0 := by
  rintro rfl
  have hev : (nthRootPoly c f).eval 0 = 0 := (mem_roots ((nthRootPoly_monic c hf).ne_zero)).mp hr
  simp only [nthRootPoly, eval_sub, eval_pow, eval_X, eval_C, zero_pow hf.ne', zero_sub,
    neg_eq_zero] at hev
  exact c.ne_zero hev

/-- Canonical multiset of the `f` nonzero complex `f`-th roots of `c : ℂˣ`. -/
def nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) : Multiset ℂˣ :=
  (nthRootPoly c f).roots.pmap Units.mk0 fun _ hr => nthRootPoly_root_ne_zero c hf hr

@[simp] theorem card_nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) :
    (nthRootMultiset c f hf).card = f := by
  unfold nthRootMultiset
  rw [Multiset.card_pmap, ← (IsAlgClosed.splits (nthRootPoly c f)).natDegree_eq_card_roots,
    nthRootPoly_natDegree c hf]

theorem prod_one_sub_nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) :
    ((nthRootMultiset c f hf).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod =
      1 - C (c : ℂ) * X ^ f := by
  have hcards : (nthRootPoly c f).roots.card = (nthRootPoly c f).natDegree :=
    (IsAlgClosed.splits (nthRootPoly c f)).natDegree_eq_card_roots.symm
  have hfac : ((nthRootPoly c f).roots.map fun r : ℂ => X - C r).prod = nthRootPoly c f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (nthRootPoly_monic c hf) hcards
  have hmap :
      (nthRootMultiset c f hf).map (fun α : ℂˣ => 1 - C (α : ℂ) * X) =
        (nthRootPoly c f).roots.map (fun r : ℂ => 1 - C r * X) := by
    have haux : ∀ (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0),
        (s.pmap Units.mk0 hs).map (fun α : ℂˣ => (1 - C (α : ℂ) * X : Polynomial ℂ)) =
          s.map (fun r : ℂ => (1 - C r * X : Polynomial ℂ)) := by
      intro s
      refine Multiset.induction_on s (fun _ => rfl) fun a t ih hs => ?_
      simp [ih]
    exact haux _ fun _ hr => nthRootPoly_root_ne_zero c hf hr
  rw [hmap]
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [eval_multiset_prod]
    simp [zero_pow hf.ne']
  · rw [eval_multiset_prod, Multiset.map_map]
    have hstep :
        ((nthRootPoly c f).roots.map ((eval z) ∘ fun r : ℂ => 1 - C r * X)) =
          (nthRootPoly c f).roots.map (fun r : ℂ => z * eval z⁻¹ (X - C r)) := by
      refine Multiset.map_congr rfl fun r _ => ?_
      simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z r]
    have hev_prod :
        ((nthRootPoly c f).roots.map (fun r : ℂ => eval z⁻¹ (X - C r))).prod =
          eval z⁻¹ (nthRootPoly c f) := by
      conv_rhs => rw [← hfac, eval_multiset_prod, Multiset.map_map]
      rfl
    rw [hstep, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcards, nthRootPoly_natDegree c hf, hev_prod]
    simp only [nthRootPoly, eval_sub, eval_pow, eval_X, eval_C, inv_pow]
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

/-- Compatibility with `SatakeParameter.ofUnramifiedHecke` and local Artin induction
(`Artin.localPoly_ind`): each place `w ∣ v` contributes
`(ofUnramifiedHecke ψ w _).eulerPolynomial.comp (X ^ f(w/v))`. -/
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

private theorem natCast_cpow_pow {q : ℕ} (hq : 0 < q) (s : ℂ) (f : ℕ) :
    ((q : ℂ) ^ s) ^ f = ((q ^ f : ℕ) : ℂ) ^ s := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqf_ne : ((q ^ f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq f).ne'
  have hlog : Complex.log ((q ^ f : ℕ) : ℂ) = (f : ℂ) * Complex.log (q : ℂ) := by
    have h1 : Complex.log ((q : ℝ) : ℂ) = (Real.log (q : ℝ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg q)).symm
    have h2 : Complex.log (((q ^ f : ℕ) : ℝ) : ℂ) = (Real.log ((q ^ f : ℕ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg (q ^ f))).symm
    simp only [Complex.ofReal_natCast] at h1 h2
    rw [h1, h2, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hqf_ne,
    ← Complex.exp_nat_mul, hlog]
  ring_nf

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
  have hq_pos : 0 < v.asIdeal.absNorm := by
    rw [v.absNorm_eq]; exact pow_pos v.resPrime.2.pos _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, CFT.Hecke.eulerDen]
  rw [natCast_cpow_pow hq_pos (-s) (w.relF (inc e)),
    ← FinPlace.absNorm_relF ((Artin.mem_above e v).mp hw)]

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

/-- Two rank-`n` Satake parameters are equal if and only if they have the same inverse local Euler
polynomial. -/
theorem ext_eulerPolynomial {n : ℕ} {a b : SatakeParameter n} :
    a = b ↔ a.eulerPolynomial = b.eulerPolynomial := by
  refine ⟨fun h => h ▸ rfl, fun h => Subtype.ext ?_⟩
  have hr : a.eulerPolynomial.roots = b.eulerPolynomial.roots := congrArg Polynomial.roots h
  unfold eulerPolynomial eigenvalues at hr
  rw [roots_eulerProd, roots_eulerProd] at hr
  refine Multiset.map_injective (fun x y hxy => ?_) hr
  exact Units.ext (inv_injective hxy)

end SatakeParameter

section GaloisInvariance

private theorem relF_ringEquiv {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
    (σ : L ≃+* M) (w : FinPlace M) :
    w.relF σ.toRingHom = 1 := by
  have h1 := FinPlace.f_eq (i := σ.toRingHom) (w := w) rfl
  have h2 := FinPlace.f_eq (i := σ.symm.toRingHom) (w := w.comap σ.toRingHom) rfl
  have hcomp : (w.comap σ.toRingHom).comap σ.symm.toRingHom = w := by
    rw [← FinPlace.comap_comp]
    have hid : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id M :=
      RingHom.ext σ.apply_symm_apply
    rw [hid, FinPlace.comap_id]
  rw [hcomp] at h2
  have hpos : 0 < w.f := w.f_pos
  have hmul : w.f * 1 = w.f * ((w.comap σ.toRingHom).relF σ.symm.toRingHom * w.relF σ.toRingHom) := by
    calc
      w.f * 1 = w.f := mul_one _
      _ = (w.comap σ.toRingHom).f * w.relF σ.toRingHom := h1
      _ = (w.f * (w.comap σ.toRingHom).relF σ.symm.toRingHom) * w.relF σ.toRingHom := by rw [h2]
      _ = w.f * ((w.comap σ.toRingHom).relF σ.symm.toRingHom * w.relF σ.toRingHom) := mul_assoc ..
  exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_of_mul_eq_mul_left hpos hmul).symm

private theorem mem_above_smul {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (σ : letI := incAlg e; Gal(L/F)) (w : FinPlace L) :
    letI := incAlg e
    σ • w ∈ Artin.above e v ↔ w ∈ Artin.above e v := by
  let := incAlg e
  rw [Artin.mem_above, Artin.mem_above, FinPlace.smul_def, ← FinPlace.comap_comp]
  have hcomm : (σ.symm : L →+* L).comp (inc e) = inc e := RingHom.ext σ.symm.commutes
  rw [hcomm]

private theorem relF_smul_eq {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L)
    (σ : letI := incAlg e; Gal(L/F)) (w : FinPlace L) :
    letI := incAlg e
    (σ • w).relF (inc e) = w.relF (inc e) := by
  let := incAlg e
  have hcomm : (σ.symm : L →+* L).comp (inc e) = inc e := RingHom.ext σ.symm.commutes
  have hcomap : (σ • w).comap (inc e) = w.comap (inc e) := by
    rw [FinPlace.smul_def, ← FinPlace.comap_comp, hcomm]
  have hf_smul : (σ • w).f = w.f := by
    have h1 := FinPlace.f_eq (i := σ.symm.toRingEquiv.toRingHom) (w := w) rfl
    rw [relF_ringEquiv σ.symm.toRingEquiv w, mul_one] at h1
    exact h1.symm
  have hL := FinPlace.f_eq (i := inc e) (w := σ • w) hcomap
  have hR := FinPlace.f_eq (i := inc e) (w := w) rfl
  have hv_pos : 0 < (w.comap (inc e)).f := (w.comap (inc e)).f_pos
  apply Nat.eq_of_mul_eq_mul_left hv_pos
  rw [← hL, ← hR, hf_smul]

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
            have hsw : σ.symm • w = w.comap σ.toRingHom := by
              rw [FinPlace.smul_def]; rfl
            rw [← hsw]
            exact (mem_above_smul e v σ.symm w).mpr hw
          (hψ _ hmem).baseChange rfl) =
      SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ := by
  let := incAlg e
  rw [SatakeParameter.ext_eulerPolynomial,
    SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    SatakeParameter.eulerPolynomial_induceUnramifiedHecke]
  refine Finset.prod_bij (fun w _ => w.comap σ.toRingHom) ?_ ?_ ?_ ?_
  · intro w hw
    have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
    rw [← hsw]
    exact (mem_above_smul e v σ.symm w).mpr hw
  · intro w₁ _ w₂ _ hEq
    have hcomp : ∀ u : FinPlace L, (u.comap σ.toRingHom).comap σ.symm.toRingHom = u := fun u => by
      rw [← FinPlace.comap_comp]
      convert FinPlace.comap_id (v := u) using 2
      apply RingHom.ext
      intro x
      exact σ.apply_symm_apply x
    calc
      w₁ = (w₁.comap σ.toRingHom).comap σ.symm.toRingHom := (hcomp w₁).symm
      _ = (w₂.comap σ.toRingHom).comap σ.symm.toRingHom := by rw [hEq]
      _ = w₂ := hcomp w₂
  · intro u hu
    refine ⟨σ • u, (mem_above_smul e v σ u).mpr hu, ?_⟩
    rw [FinPlace.smul_def, ← FinPlace.comap_comp]
    convert FinPlace.comap_id (v := u) using 2
    apply RingHom.ext
    intro x
    exact σ.symm_apply_apply x
  · intro w hw
    have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
    have hmem : w.comap σ.toRingHom ∈ Artin.above e v := by
      rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw
    have heul : (ψ.baseChange σ.toRingHom).euler w = ψ.euler (w.comap σ.toRingHom) := by
      rw [(hψ _ hmem).euler_baseChange rfl, relF_ringEquiv σ.toRingEquiv w, pow_one]
    have hrelF : w.relF (inc e) = (w.comap σ.toRingHom).relF (inc e) := by
      rw [← hsw, relF_smul_eq e σ.symm w]
    rw [heul, hrelF]

end GaloisInvariance

/-! ### Section 3: Unconditional Galois descent-fiber characterization -/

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

private theorem coeff_one_prod_one_sub_C_mul_X {R ι : Type*} [CommRing R]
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

private theorem sum_monoidHom_units_eq
    {Q : Type*} [Group Q] [Fintype Q] (θ : Q →* (↥qbar)ˣ) :
    (∑ q : Q, ((θ q : (↥qbar)ˣ) : qbar)) =
      if θ = 1 then (Fintype.card Q : qbar) else 0 := by
  split_ifs with h1
  · subst h1
    simp
  · have hne : ∃ q₀ : Q, θ q₀ ≠ 1 := by
      by_contra hall
      simp only [not_exists, Decidable.not_not] at hall
      exact h1 (MonoidHom.ext hall)
    obtain ⟨q₀, hq₀⟩ := hne
    have hmul :
        (((θ q₀ : (↥qbar)ˣ) : qbar) - 1) *
          (∑ q : Q, ((θ q : (↥qbar)ˣ) : qbar)) = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          (∑ q : Q, ((θ q₀ : (↥qbar)ˣ) : qbar) * ((θ q : (↥qbar)ˣ) : qbar)) =
            ∑ q : Q, ((θ q : (↥qbar)ˣ) : qbar) := by
        have hstep : ∀ q : Q,
            ((θ q₀ : (↥qbar)ˣ) : qbar) * ((θ q : (↥qbar)ˣ) : qbar) =
              ((θ (q₀ * q) : (↥qbar)ˣ) : qbar) := fun q => by
          rw [map_mul, Units.val_mul]
        simp_rw [hstep]
        exact Fintype.sum_equiv (Equiv.mulLeft q₀) _ _ fun _ => rfl
      rw [hshift, sub_self]
    have hc_ne : ((θ q₀ : (↥qbar)ˣ) : qbar) - 1 ≠ 0 := by
      intro hsub
      have hval : ((θ q₀ : (↥qbar)ˣ) : qbar) = 1 := sub_eq_zero.mp hsub
      exact hq₀ (Units.ext hval)
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne

private theorem exists_char_eq_of_pointwise_sum_eq
    {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Fintype I] (α : I → CFT.Char G) (β : I → CFT.Char G) (i₀ : I)
    (hsum : ∀ g : G, ∑ i : I, (α i g : qbar) = ∑ i : I, (β i g : qbar)) :
    ∃ i : I, α i = β i₀ := by
  let N : Subgroup G := (⨅ i : I, (α i).ker) ⊓ (⨅ i : I, (β i).ker)
  have hN_norm : N.Normal := by
    have h₁ : (⨅ i : I, (α i).ker).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
    have h₂ : (⨅ i : I, (β i).ker).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
    infer_instance
  have hN_open : IsOpen (N : Set G) := by
    have hset : (N : Set G) =
        (⋂ i : I, ((α i).ker : Set G)) ∩ (⋂ i : I, ((β i).ker : Set G)) := by
      ext g; simp [N]
    rw [hset]
    exact (isOpen_iInter_of_finite fun i => (α i).isOpen_ker).inter
      (isOpen_iInter_of_finite fun i => (β i).isOpen_ker)
  have _ : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN_open
  have _ : Finite (G ⧸ N) := finite_of_compact_of_discrete
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let φ₁ : I → (G ⧸ N) →* (↥qbar)ˣ := fun i =>
    QuotientGroup.lift N (α i).toUnits fun g hg => by
      have hmem : g ∈ (α i).ker := (Subgroup.mem_iInf.mp hg.1) i
      exact (CFT.Char.ker_toUnits (α i)) ▸ hmem
  let φ₂ : I → (G ⧸ N) →* (↥qbar)ˣ := fun i =>
    QuotientGroup.lift N (β i).toUnits fun g hg => by
      have hmem : g ∈ (β i).ker := (Subgroup.mem_iInf.mp hg.2) i
      exact (CFT.Char.ker_toUnits (β i)) ▸ hmem
  have hQ_sum : ∀ q : G ⧸ N,
      (∑ i : I, ((φ₁ i q : (↥qbar)ˣ) : qbar)) =
        ∑ i : I, ((φ₂ i q : (↥qbar)ˣ) : qbar) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact hsum g
  let pairHom (θ η : (G ⧸ N) →* (↥qbar)ˣ) : (G ⧸ N) →* (↥qbar)ˣ :=
    MonoidHom.mk' (fun q => θ q * (η q)⁻¹) fun a b => by
      rw [map_mul, map_mul, mul_comm (η a) (η b), mul_inv_rev]
      exact mul_mul_mul_comm (θ a) (θ b) (η a)⁻¹ (η b)⁻¹
  have hinner :
      (∑ i : I, ∑ q : G ⧸ N, ((pairHom (φ₁ i) (φ₂ i₀) q : (↥qbar)ˣ) : qbar)) =
        ∑ i : I, ∑ q : G ⧸ N, ((pairHom (φ₂ i) (φ₂ i₀) q : (↥qbar)ˣ) : qbar) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [pairHom, MonoidHom.mk'_apply, Units.val_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hQ_sum q]
  simp_rw [sum_monoidHom_units_eq] at hinner
  have hrhs_nat :
      (∑ i : I, if pairHom (φ₂ i) (φ₂ i₀) = 1 then (Fintype.card (G ⧸ N) : qbar) else 0) =
        ((∑ i : I, if pairHom (φ₂ i) (φ₂ i₀) = 1 then Fintype.card (G ⧸ N) else 0 : ℕ) : qbar) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hi₀_eq : pairHom (φ₂ i₀) (φ₂ i₀) = 1 := by
    ext q
    simp [pairHom]
  have hQ_pos : 0 < Fintype.card (G ⧸ N) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hnat_pos :
      0 < (∑ i : I, if pairHom (φ₂ i) (φ₂ i₀) = 1 then Fintype.card (G ⧸ N) else 0 : ℕ) := by
    let fNat : I → ℕ := fun i =>
      if pairHom (φ₂ i) (φ₂ i₀) = 1 then Fintype.card (G ⧸ N) else 0
    have hle : fNat i₀ ≤ ∑ i : I, fNat i :=
      Finset.single_le_sum (f := fNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    dsimp only [fNat] at hle
    simp only [hi₀_eq, ↓reduceIte] at hle
    exact lt_of_lt_of_le hQ_pos hle
  have hrhs_ne :
      (∑ i : I, if pairHom (φ₂ i) (φ₂ i₀) = 1 then (Fintype.card (G ⧸ N) : qbar) else 0) ≠ 0 := by
    rw [hrhs_nat]
    exact Nat.cast_ne_zero.mpr hnat_pos.ne'
  rw [← hinner] at hrhs_ne
  have hex : ∃ i : I, pairHom (φ₁ i) (φ₂ i₀) = 1 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hzero :
        (∑ i : I, if pairHom (φ₁ i) (φ₂ i₀) = 1 then (Fintype.card (G ⧸ N) : qbar) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hnone i]
    exact hrhs_ne hzero
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  ext g
  have hq : pairHom (φ₁ i) (φ₂ i₀) (QuotientGroup.mk' N g) = 1 := by
    rw [hi]; rfl
  have hmul_one : φ₁ i (QuotientGroup.mk' N g) * (φ₂ i₀ (QuotientGroup.mk' N g))⁻¹ = 1 := hq
  have hu_eq : φ₁ i (QuotientGroup.mk' N g) = φ₂ i₀ (QuotientGroup.mk' N g) :=
    mul_inv_eq_one.mp hmul_one
  have h₁_app : ((φ₁ i (QuotientGroup.mk' N g) : (↥qbar)ˣ) : qbar) = α i g := rfl
  have h₂_app : ((φ₂ i₀ (QuotientGroup.mk' N g) : (↥qbar)ˣ) : qbar) = β i₀ g := rfl
  exact congrArg Subtype.val (h₁_app.symm.trans ((congrArg Units.val hu_eq).trans h₂_app))

private theorem above_unramified_relF_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hunram : ∀ w ∈ Artin.above e v, w.e = 1) :
    letI := incAlg e
    ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L := by
  let := incAlg e
  have hrelE : ∀ w ∈ Artin.above e v, w.relE (inc e) = 1 := by
    intro w hw
    have he := FinPlace.e_eq ((Artin.mem_above e v).mp hw)
    rw [hunram w hw] at he
    exact Nat.eq_one_of_mul_eq_one_left he.symm
  have hsum1 :
      ∑ w ∈ Artin.above e v, w.relF (inc e) =
        ∑ w : FinPlace.Above (inc e) v, (Place.fin w.1).relDeg (inc e) := by
    have hbij :
        ∑ w : FinPlace.Above (inc e) v, (Place.fin w.1).relDeg (inc e) =
          ∑ w ∈ Artin.above e v, (Place.fin w).relDeg (inc e) := by
      refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
      · intro w _; exact (Artin.mem_above e v).mpr w.2
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw; exact ⟨⟨w, (Artin.mem_above e v).mp hw⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [FinPlace.relDeg_fin, hrelE w hw, one_mul]
  rw [hsum1]
  have hsum2 :
      ∑ w : FinPlace.Above (inc e) v, (Place.fin w.1).relDeg (inc e) =
        ∑ u : Place.Above (inc e) (Place.fin v), u.1.relDeg (inc e) :=
    (FinPlace.aboveEquiv (inc e) v).sum_comp fun u => u.1.relDeg (inc e)
  rw [hsum2]
  exact Place.sum_relDeg F L (Place.fin v)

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
    rw [← hsw, relF_smul_eq e σ.symm w, hw_relF1]
  have hΦ_surj : ∀ u ∈ Artin.above e v, ∃ g : Gal(L/F), Φ g = u := by
    intro u hu_mem
    have hu_comap : (Place.fin u).comap (algebraMap F L) = (Place.fin w).comap (algebraMap F L) := by
      change Place.fin (u.comap (inc e)) = Place.fin (w.comap (inc e))
      rw [(Artin.mem_above e v).mp hu_mem]
    obtain ⟨g, hg⟩ := Place.exists_smul hu_comap
    have hgu : g • u = w := Place.fin.inj hg
    have hu_inv : g⁻¹ • w = u := by rw [← hgu, inv_smul_smul]
    exact ⟨g, hu_inv⟩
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
      rw [(hψ (Φ σ) (hΦ_mem σ)).euler_baseChange rfl, relF_ringEquiv σ.toRingEquiv w, pow_one]
    rw [heul]
  rw [hrewrite ψ₁ hψ₁, hrewrite ψ₂ hψ₂] at hpoly
  have hcoeff := congrArg (fun p : Polynomial ℂ => - p.coeff 1) hpoly
  rw [coeff_one_prod_one_sub_C_mul_X, coeff_one_prod_one_sub_C_mul_X, neg_neg, neg_neg] at hcoeff
  apply (algebraMap qbar ℂ).injective
  rw [map_sum, map_sum]
  exact hcoeff

/-- **Unconditional Arthur–Clozel / Labesse–Langlands Automorphic-Induction Descent-Fiber Theorem**:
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
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  have : Local.FrobeniusDensity := Local.FrobeniusDensity.assemblyStep
  let α : Gal(L/F) → CFT.GalChar L := fun σ => (ψ₁.baseChange σ.toRingHom).galois
  let β : Gal(L/F) → CFT.GalChar L := fun σ => (ψ₂.baseChange σ.toRingHom).galois
  let β₀ : CFT.GalChar L := ψ₂.galois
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
  have hmatch₁ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (σ : Gal(L/F)) (ι : qbar →+* Local.Qpbar p),
        CFT.FrobMatch (α σ) (ψ₁.baseChange σ.toRingHom) ι :=
    Filter.eventually_all.mpr fun σ =>
      CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois (ψ₁.baseChange σ.toRingHom))
  have hmatch₂ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (σ : Gal(L/F)) (ι : qbar →+* Local.Qpbar p),
        CFT.FrobMatch (β σ) (ψ₂.baseChange σ.toRingHom) ι :=
    Filter.eventually_all.mpr fun σ =>
      CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois (ψ₂.baseChange σ.toRingHom))
  have hmatch₀ : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ ι : qbar →+* Local.Qpbar p, CFT.FrobMatch β₀ ψ₂ ι :=
    CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois ψ₂)
  let P : Nat.Primes → Prop := fun p =>
    (∀ w : FinPlace L, w.resPrime = p → w.e = 1) ∧
    (∀ w : FinPlace L, w.resPrime = p → ψ₁.Unramified w) ∧
    (∀ w : FinPlace L, w.resPrime = p → ψ₂.Unramified w) ∧
    (∀ (σ : Gal(L/F)) (ι : qbar →+* Local.Qpbar p),
      CFT.FrobMatch (α σ) (ψ₁.baseChange σ.toRingHom) ι) ∧
    (∀ (σ : Gal(L/F)) (ι : qbar →+* Local.Qpbar p),
      CFT.FrobMatch (β σ) (ψ₂.baseChange σ.toRingHom) ι) ∧
    (∀ ι : qbar →+* Local.Qpbar p, CFT.FrobMatch β₀ ψ₂ ι) ∧
    (∀ (v : FinPlace F), v.resPrime = p →
      ∀ (hdeg : ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
        (h₁ : ∀ w ∈ Artin.above e v, ψ₁.Unramified w)
        (h₂ : ∀ w ∈ Artin.above e v, ψ₂.Unramified w),
        SatakeParameter.induceUnramifiedHecke e ψ₁ v hdeg h₁ =
          SatakeParameter.induceUnramifiedHecke e ψ₂ v hdeg h₂)
  have hP : ∀ᶠ p : Nat.Primes in cofinite, P p := by
    filter_upwards [hinert_L, hunram₁_p, hunram₂_p, hmatch₁, hmatch₂, hmatch₀, heq] with
      p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hpointwise : ∀ τ : GK L,
      (∑ σ : Gal(L/F), (α σ τ : qbar) = ∑ σ : Gal(L/F), (β σ τ : qbar)) ∧
        (β 1 τ : qbar) = (β₀ τ : qbar) := by
    intro τ
    let U : Subgroup (GK L) :=
      ((⨅ σ : Gal(L/F), (α σ).ker) ⊓ (⨅ σ : Gal(L/F), (β σ).ker)) ⊓ β₀.ker
    have hU_open : IsOpen (U : Set (GK L)) := by
      have hset : (U : Set (GK L)) =
          ((⋂ σ : Gal(L/F), ((α σ).ker : Set (GK L))) ∩
            (⋂ σ : Gal(L/F), ((β σ).ker : Set (GK L)))) ∩ (β₀.ker : Set (GK L)) := by
        ext g; simp [U]
      rw [hset]
      exact ((isOpen_iInter_of_finite fun σ => (α σ).isOpen_ker).inter
        (isOpen_iInter_of_finite fun σ => (β σ).isOpen_ker)).inter β₀.isOpen_ker
    let W : Set (GK L) := {g : GK L | g * τ ∈ U}
    have hW_open : IsOpen W := by
      change IsOpen ((fun g : GK L => g * τ) ⁻¹' (U : Set (GK L)))
      exact hU_open.preimage (continuous_id.mul continuous_const)
    have hτ_mem : τ⁻¹ ∈ W := by
      show τ⁻¹ * τ ∈ U
      rw [inv_mul_cancel]
      exact U.one_mem
    have hdense := Local.FrobeniusDensity.dense L P hP
    obtain ⟨g, ⟨hgW, ⟨p, hpP, ι, hbot, hgFrob⟩⟩⟩ :=
      mem_closure_iff.mp (hdense τ⁻¹) W hW_open hτ_mem
    let w := Local.finPlace L ι
    have hw_deg : w.deg = 1 := (Local.localField_eq_bot_iff L ι).mp hbot
    let v := w.comap (inc e)
    have hv_p : v.resPrime = p := by
      apply Subtype.ext
      rw [FinPlace.resPrime_comap (inc e), Local.resPrime_finPlace L ι]
    have hunram_v : ∀ u ∈ Artin.above e v, u.e = 1 := by
      intro u hu
      apply hpP.1 u
      apply Subtype.ext
      rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu, hv_p]
    have h₁_v : ∀ u ∈ Artin.above e v, ψ₁.Unramified u := by
      intro u hu
      apply hpP.2.1 u
      apply Subtype.ext
      rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu, hv_p]
    have h₂_v : ∀ u ∈ Artin.above e v, ψ₂.Unramified u := by
      intro u hu
      apply hpP.2.2.1 u
      apply Subtype.ext
      rw [← FinPlace.resPrime_comap (inc e), (Artin.mem_above e v).mp hu, hv_p]
    have hSatEq := hpP.2.2.2.2.2.2 v hv_p (above_unramified_relF_sum e v hunram_v) h₁_v h₂_v
    have hsum_eul :=
      sum_gal_euler_eq_of_degree_one e ψ₁ ψ₂ hw_deg hunram_v h₁_v h₂_v hSatEq
    obtain ⟨s, hs, hgs⟩ := (Local.isGeoFrobK_iff L ι).mp hgFrob
    have hw_mem : w ∈ Artin.above e v := (Artin.mem_above e v).mpr rfl
    have heval_char : ∀ (χ : CFT.GalChar L) (φ : CFT.Hecke L),
        φ.Unramified w → CFT.FrobMatch χ φ ι → g * τ ∈ χ.ker → (χ τ : qbar) = φ.euler w := by
      intro χ φ hφ_unram hfm hker
      have hg_val : χ g = (φ.euler w)⁻¹ := hgs ▸ (hfm.at_frob hs)
      have hgτ : χ (g * τ) = 1 := hker
      rw [map_mul, hg_val] at hgτ
      have heul_ne : φ.euler w ≠ 0 := φ.euler_ne_zero.mpr hφ_unram
      calc
        (χ τ : qbar) = (φ.euler w * (φ.euler w)⁻¹) * χ τ := by
          rw [mul_inv_cancel₀ heul_ne, one_mul]
        _ = φ.euler w * ((φ.euler w)⁻¹ * χ τ) := mul_assoc ..
        _ = φ.euler w * 1 := by rw [hgτ]
        _ = φ.euler w := mul_one _
    have hα_val : ∀ σ : Gal(L/F), (α σ τ : qbar) = (ψ₁.baseChange σ.toRingHom).euler w := by
      intro σ
      have hm : w.comap σ.toRingHom ∈ Artin.above e v := by
        have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
        rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw_mem
      exact heval_char (α σ) (ψ₁.baseChange σ.toRingHom) ((h₁_v _ hm).baseChange rfl)
        (hpP.2.2.2.1 σ ι) ((Subgroup.mem_iInf.mp hgW.1.1) σ)
    have hβ_val : ∀ σ : Gal(L/F), (β σ τ : qbar) = (ψ₂.baseChange σ.toRingHom).euler w := by
      intro σ
      have hm : w.comap σ.toRingHom ∈ Artin.above e v := by
        have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
        rw [← hsw]; exact (mem_above_smul e v σ.symm w).mpr hw_mem
      exact heval_char (β σ) (ψ₂.baseChange σ.toRingHom) ((h₂_v _ hm).baseChange rfl)
        (hpP.2.2.2.2.1 σ ι) ((Subgroup.mem_iInf.mp hgW.1.2) σ)
    have hβ₀_val : (β₀ τ : qbar) = ψ₂.euler w :=
      heval_char β₀ ψ₂ (h₂_v w hw_mem) (hpP.2.2.2.2.2.1 ι) hgW.2
    refine ⟨?_, ?_⟩
    · simp_rw [hα_val, hβ_val]
      exact hsum_eul
    · rw [hβ_val 1, hβ₀_val]
      have hid : (1 : Gal(L/F)).toRingHom = RingHom.id L := by ext x; rfl
      have hcomap_id : w.comap (1 : Gal(L/F)).toRingHom = w := by
        rw [hid, FinPlace.comap_id]
      have hm1 : w.comap (1 : Gal(L/F)).toRingHom ∈ Artin.above e v := by
        rw [hcomap_id]; exact hw_mem
      rw [(h₂_v _ hm1).euler_baseChange rfl, relF_ringEquiv (1 : Gal(L/F)).toRingEquiv w,
        pow_one, hcomap_id]
  obtain ⟨σ, hσ_eq⟩ :=
    exists_char_eq_of_pointwise_sum_eq α β (1 : Gal(L/F)) (fun τ => (hpointwise τ).1)
  have hβ1 : β 1 = β₀ := by
    ext τ
    simpa using (hpointwise τ).2
  rw [hβ1] at hσ_eq
  exact ⟨σ, (CFT.heckeEquiv.symm.injective hσ_eq).symm⟩

/-- **Unconditional Galois Automorphic-Induction Descent-Fiber Equivalence**:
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
