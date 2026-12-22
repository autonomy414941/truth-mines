-- SPDX-License-Identifier: MIT
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TruthMines.Core.NumberTheory.Arith.CFT.BaseChange
public import TruthMines.Core.NumberTheory.Arith.CFT.Dual
public import TruthMines.Core.NumberTheory.Arith.CFT.NormCharacter
public import TruthMines.Core.NumberTheory.Automorphic.HeckeInduction
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.Positivity
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
import TruthMines.Core.NumberTheory.Arith.CFT.FrobMatch
import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch
import TruthMines.Core.NumberTheory.Arith.Local.Frob
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Unramified local base change, Mackey projection formulas, and Hecke base-change fibers

For the `gln-automorphic` foundation track (`TruthMines/Core/FOUNDATIONS.md`, Track 1, Stage 3:
"Prime-degree cyclic automorphic induction and quadratic base change / descent for `GL_n(𝔸_F)`,
including characterization of the descent fiber (Arthur–Clozel)"), this module supplies the
unramified local `SatakeParameter` side of base change together with the global class-field-theoretic
base-change kernel and all-rank principal-series Hecke base-change fiber characterization:

1. **Global Artin-reciprocity base-change kernel and all-rank Hecke base-change fiber**:
   - For any extension of number fields `e : F ≤ L`, `heckeBaseChangeKer e` is the kernel of
     idèle-norm base change `CFT.Hecke.baseChangeHom (inc e)` (agreeing with `CFT.Descent.ann χ`
     when `L = χ.H`, `heckeBaseChangeKer_eq_descentAnn`), and every `χ ∈ heckeBaseChangeKer e` is
     automatically unramified at every unramified base place `v` of `L / F`
     (`unramified_of_mem_heckeBaseChangeKer`).
   - When `L / F` is finite Galois (abelian or non-abelian), global Artin reciprocity (`CFT.Full`)
     furnishes a canonical multiplicative isomorphism
     `galCharEquivHeckeBaseChangeKer e : (Gal(L/F) →* (↥qbar)ˣ) ≃* heckeBaseChangeKer e`, proving
     `Nat.card (heckeBaseChangeKer e) = Nat.card (Abelianization Gal(L/F))`
     (`card_heckeBaseChangeKer`) and `Nat.card (heckeBaseChangeKer e) = Module.finrank F L` when
     `Gal(L/F)` is abelian (`card_heckeBaseChangeKer_of_abelian`).
   - Combining topological Chebotarev density (`Local.FrobeniusDensity`) at degree-one places of `L`
     with compact-group Artin character orthogonality (`Artin.pairing`) by induction on the rank `n`,
     two rank-`n` isobaric families `ψ, φ : Fin n → CFT.Hecke F` have equal base-changed unramified
     Satake parameters (`SatakeParameter.baseChange`) over `L` above all but finitely many rational
     primes if and only if they lie in the same `Equiv.Perm (Fin n) ⋉ (heckeBaseChangeKer e)^n`
     orbit (`finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff`,
     `finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff_galChar`, specializing at
     `n = 1` to `ofUnramifiedHecke_baseChange_eventually_eq_iff`).
2. **All-rank unramified Mackey restriction (`BC_{L/F} ∘ AI_{L/F}`) and abelian projection
   (`AI_{L/F} ∘ BC_{L/F}`)**:
   - Following W. Casselman, *The unramified principal series of p-adic groups. I. The spherical
     function*, Compositio Math. 40 (1980), 387–406, and J. Arthur and L. Clozel, *Simple Algebras,
     Base Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120,
     Princeton University Press, 1989, Ch. I, §6 and Ch. III, §§1–6, `SatakeParameter.baseChange`
     raises Satake eigenvalues to the relative residue degree `w.relF i` and `SatakeParameter.induce`
     defines all-rank unramified automorphic induction.
   - For any finite Galois extension `e : F ≤ L` and any rank-`n` local family `b` above an
     unramified base place `v`, `baseChange_induce_eq_finsetDirectSum` proves the unramified local
     Mackey restriction `BC_w(AI_{L/F}(b)) = ⨁_{σ ∈ Gal(L/F)} b_{σ⁻¹ · w}` (recovering the
     Hecke-character case `baseChange_induceUnramifiedHecke_eq_finsetDirectSum`).
   - For any finite abelian Galois extension `e : F ≤ L`, `induce_baseChange_eq_finsetDirectSum_twists`
     proves the unramified local projection formula
     `AI_{L/F}(BC_{L/F}(a)) = ⨁_{χ ∈ heckeBaseChangeKer e} (a ⊗ χ_v)`, with local `L`-factor and
     Rankin–Selberg (`RankinSelberg.eigenProducts`) corollaries
     `eulerDen_baseChange_prod_above_eq_prod_twists` and
     `rankinSelberg_eulerDen_baseChange_prod_above_eq_prod_twists`.

**Scope boundary.** This module formalizes the unramified local `SatakeParameter` side of base
change and induction together with global `CFT.Hecke` principal-series descent fibers; it does not
define global cuspidal `GL_n(𝔸_F)` automorphic representations, prove Strong Multiplicity One for
`n ≥ 2`, or construct the global trace-formula base-change lift of Arthur–Clozel (1989), Ch. III.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Filter Topology NumberField Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical BigOperators IsMulCommutative Local

/-! ### Section 1: Unramified Satake base change, character twists, direct sums, and induction -/

namespace SatakeParameter

/-- Reindex a `SatakeParameter` along a propositional rank equality `m = n`. -/
protected def cast {m n : ℕ} (h : m = n) (a : SatakeParameter m) : SatakeParameter n :=
  ⟨a.1, h ▸ a.2⟩

@[simp] theorem eigenvalues_cast {m n : ℕ} (h : m = n) (a : SatakeParameter m) :
    (a.cast h).eigenvalues = a.eigenvalues := rfl

@[simp] theorem eulerPolynomial_cast {m n : ℕ} (h : m = n) (a : SatakeParameter m) :
    (a.cast h).eulerPolynomial = a.eulerPolynomial := rfl

@[simp] theorem eulerDen_cast {K : Type*} [Field K] [NumberField K]
    {m n : ℕ} (h : m = n) (a : SatakeParameter m) (v : FinPlace K) (s : ℂ) :
    (a.cast h).eulerDen v s = a.eulerDen v s := rfl

/-- Underlying multiset of complex Satake eigenvalues (forgetting unit proofs), matching the
multiset input of `RankinSelberg.eigenProducts`. -/
def complexEigenvalues {n : ℕ} (a : SatakeParameter n) : Multiset ℂ :=
  a.eigenvalues.map Units.val

/-- Adams power operation raising every Satake eigenvalue to the `f`-th power. -/
def pow {n : ℕ} (a : SatakeParameter n) (f : ℕ) : SatakeParameter n :=
  ⟨a.eigenvalues.map fun α => α ^ f, by simp⟩

@[simp] theorem eigenvalues_pow {n : ℕ} (a : SatakeParameter n) (f : ℕ) :
    (a.pow f).eigenvalues = a.eigenvalues.map fun α => α ^ f := rfl

/-- Local unramified base change of a rank-`n` Satake parameter along `i : K →+* L` at
`w : FinPlace L`, raising each Satake eigenvalue to the relative residue degree `w.relF i`. -/
def baseChange {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* L) (w : FinPlace L) {n : ℕ} (a : SatakeParameter n) : SatakeParameter n :=
  a.pow (w.relF i)

/-- Rank-one unramified base change agrees with idèle-norm base change `CFT.Hecke.baseChange`. -/
theorem baseChange_ofUnramifiedHecke {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (i : K →+* L) (ψ : CFT.Hecke K)
    {v : FinPlace K} {w : FinPlace L} (hw : w.comap i = v) (hψ : ψ.Unramified v) :
    (ofUnramifiedHecke ψ v hψ).baseChange i w =
      ofUnramifiedHecke (ψ.baseChange i) w (hψ.baseChange hw) := by
  apply Subtype.ext
  simp only [baseChange, pow, ofUnramifiedHecke, eigenvalues,
    Multiset.map_singleton, Multiset.singleton_inj]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, hψ.euler_baseChange hw]
  exact (map_pow (algebraMap qbar ℂ) (ψ.euler v) (w.relF i)).symm

/-- Twist a rank-`n` Satake parameter by scaling every eigenvalue by `u : ℂˣ`. -/
def twist (u : ℂˣ) {n : ℕ} (a : SatakeParameter n) : SatakeParameter n :=
  ⟨a.eigenvalues.map fun α => u * α, by simp⟩

/-- Local unramified character twist `a ⊗ χ_v` of a rank-`n` Satake parameter by an unramified
finite-order Hecke character `χ : CFT.Hecke K` at `v : FinPlace K`. -/
def twistHecke {K : Type*} [Field K] [NumberField K]
    (χ : CFT.Hecke K) (v : FinPlace K) (hχ : χ.Unramified v)
    {n : ℕ} (a : SatakeParameter n) : SatakeParameter n :=
  a.twist (Units.mk0 (χ.euler v : ℂ) (by exact_mod_cast (χ.euler_ne_zero.mpr hχ)))

/-- Finite-family isobaric direct sum `⨁_{j ∈ s} a_j` of rank-`n` Satake parameters. -/
def finsetDirectSum {ι : Type*} (s : Finset ι) {n : ℕ} (a : ι → SatakeParameter n) :
    SatakeParameter (s.card * n) :=
  ⟨s.val.bind fun j => (a j).eigenvalues, by
    have h1 : (s.val.map (Multiset.card ∘ fun j => (a j).eigenvalues)) =
        s.val.map (fun _ => n) :=
      Multiset.map_congr rfl fun j _ => (a j).card_eigenvalues
    rw [Multiset.card_bind, h1, Multiset.map_const', Multiset.sum_replicate,
      Finset.card_def, smul_eq_mul]⟩

theorem eulerPolynomial_finsetDirectSum {ι : Type*} (s : Finset ι) {n : ℕ}
    (a : ι → SatakeParameter n) :
    (finsetDirectSum s a).eulerPolynomial = ∏ j ∈ s, (a j).eulerPolynomial := by
  unfold eulerPolynomial eigenvalues finsetDirectSum
  dsimp only
  rw [Multiset.map_bind, Multiset.prod_bind]
  rfl

theorem eulerDen_finsetDirectSum {K ι : Type*} [Field K] [NumberField K]
    (s : Finset ι) {n : ℕ} (a : ι → SatakeParameter n) (v : FinPlace K) (z : ℂ) :
    (finsetDirectSum s a).eulerDen v z = ∏ j ∈ s, (a j).eulerDen v z := by
  simp [eulerDen, eulerPolynomial_finsetDirectSum, eval_prod]

theorem baseChange_finsetDirectSum {K L ι : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (i : K →+* L) (w : FinPlace L)
    (s : Finset ι) {n : ℕ} (a : ι → SatakeParameter n) :
    (finsetDirectSum s a).baseChange i w =
      finsetDirectSum s (fun j => (a j).baseChange i w) := by
  apply Subtype.ext
  unfold baseChange pow finsetDirectSum eigenvalues
  dsimp only
  rw [Multiset.map_bind]

private theorem multiset_map_sprod {α₁ α₂ β₁ β₂ : Type*}
    (f : α₁ → β₁) (g : α₂ → β₂) (s : Multiset α₁) (t : Multiset α₂) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (fun p => (f p.1, g p.2)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih, Multiset.map_map]

/-- Complex conjugation of Satake eigenvalues (`α ↦ star α`), matching the Hermitian second-factor
convention in `RankinSelberg.eigenProducts`. -/
def conj {n : ℕ} (a : SatakeParameter n) : SatakeParameter n :=
  ⟨a.eigenvalues.map (Units.map (starRingEnd ℂ).toMonoidHom), by simp⟩

@[simp] theorem baseChange_conj {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (i : K →+* L) (w : FinPlace L) {n : ℕ} (a : SatakeParameter n) :
    a.conj.baseChange i w = (a.baseChange i w).conj := by
  apply Subtype.ext
  simp [baseChange, pow, conj, eigenvalues, Multiset.map_map, ← map_pow]

/-- Rankin–Selberg tensor product `a ⊗ b` of rank-`m` and rank-`n` Satake parameters. -/
def tensor {m n : ℕ} (a : SatakeParameter m) (b : SatakeParameter n) :
    SatakeParameter (m * n) :=
  ⟨(a.eigenvalues ×ˢ b.eigenvalues).map fun p => p.1 * p.2, by simp⟩

theorem baseChange_tensor {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (i : K →+* L) (w : FinPlace L) {m n : ℕ}
    (a : SatakeParameter m) (b : SatakeParameter n) :
    (a.tensor b).baseChange i w = (a.baseChange i w).tensor (b.baseChange i w) := by
  apply Subtype.ext
  unfold baseChange pow tensor eigenvalues
  dsimp only
  rw [multiset_map_sprod, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => mul_pow p.1 p.2 _

theorem twist_tensor_left (u : ℂˣ) {m n : ℕ}
    (a : SatakeParameter m) (b : SatakeParameter n) :
    (a.twist u).tensor b = (a.tensor b).twist u := by
  apply Subtype.ext
  unfold twist tensor eigenvalues
  dsimp only
  have hprod : ((a.1.map fun α : ℂˣ => u * α) ×ˢ b.1) =
      (a.1 ×ˢ b.1).map (fun p : ℂˣ × ℂˣ => (u * p.1, p.2)) := by
    have hb : b.1 = b.1.map id := (Multiset.map_id b.1).symm
    conv_lhs => rw [hb]
    exact multiset_map_sprod (fun α : ℂˣ => u * α) id a.1 b.1
  rw [hprod, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => mul_assoc u p.1 p.2

theorem twistHecke_tensor_left {K : Type*} [Field K] [NumberField K]
    (χ : CFT.Hecke K) (v : FinPlace K) (hχ : χ.Unramified v) {m n : ℕ}
    (a : SatakeParameter m) (b : SatakeParameter n) :
    (a.twistHecke χ v hχ).tensor b = (a.tensor b).twistHecke χ v hχ :=
  twist_tensor_left _ a b

/-- Compatibility with `RankinSelberg.eigenProducts`: the complex eigenvalues of `a.tensor b.conj`
agree as a multiset with `RankinSelberg.eigenProducts a.complexEigenvalues b.complexEigenvalues`. -/
theorem complexEigenvalues_tensor_conj {m n : ℕ}
    (a : SatakeParameter m) (b : SatakeParameter n) :
    (a.tensor b.conj).complexEigenvalues =
      RankinSelberg.eigenProducts a.complexEigenvalues b.complexEigenvalues := by
  unfold complexEigenvalues tensor conj RankinSelberg.eigenProducts eigenvalues
  dsimp only
  have ha : (a.1 ×ˢ b.1.map ⇑(Units.map (starRingEnd ℂ).toMonoidHom)) =
      (a.1 ×ˢ b.1).map (fun p : ℂˣ × ℂˣ => (p.1, (Units.map (starRingEnd ℂ).toMonoidHom) p.2)) := by
    have h1 : a.1 = a.1.map id := (Multiset.map_id a.1).symm
    conv_lhs => rw [h1]
    exact multiset_map_sprod id ⇑(Units.map (starRingEnd ℂ).toMonoidHom) a.1 b.1
  rw [ha, multiset_map_sprod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  rfl

/-- All-rank unramified automorphic induction: given an extension `e : F ≤ L`, an unramified base
place `v : FinPlace F` (`∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L`), and a family
`b` of rank-`n` Satake parameters at `w ∈ Artin.above e v`, replaces every Satake eigenvalue at `w`
by its `w.relF (inc e)` complex `f(w/v)`-th roots to form a Satake parameter of rank
`Module.finrank F L * n`. -/
def induce {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (b : (w : FinPlace L) → w ∈ Artin.above e v → SatakeParameter n) :
    letI := incAlg e
    SatakeParameter (Module.finrank F L * n) :=
  letI := incAlg e
  ⟨(Artin.above e v).attach.val.bind fun w =>
      (b w.1 w.2).eigenvalues.bind fun β =>
        nthRootMultiset β (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1), by
    have hinner : ∀ w : {w // w ∈ Artin.above e v},
        ((b w.1 w.2).eigenvalues.bind fun β =>
          nthRootMultiset β (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1)).card =
          w.1.relF (inc e) * n := by
      intro w
      have hmap :
          ((b w.1 w.2).eigenvalues.map (Multiset.card ∘ fun β =>
            nthRootMultiset β (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1))) =
            (b w.1 w.2).eigenvalues.map (fun _ => w.1.relF (inc e)) :=
        Multiset.map_congr rfl fun β _ => card_nthRootMultiset _ _ _
      rw [Multiset.card_bind, hmap, Multiset.map_const', Multiset.sum_replicate,
        (b w.1 w.2).card_eigenvalues, smul_eq_mul, mul_comm]
    have houter :
        ((Artin.above e v).attach.val.map (Multiset.card ∘ fun w : {w // w ∈ Artin.above e v} =>
          (b w.1 w.2).eigenvalues.bind fun β =>
            nthRootMultiset β (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1))) =
          (Artin.above e v).attach.val.map (fun w => w.1.relF (inc e) * n) :=
      Multiset.map_congr rfl fun w _ => hinner w
    rw [Multiset.card_bind, houter]
    change ∑ w ∈ (Artin.above e v).attach, (w.1.relF (inc e) * n) = Module.finrank F L * n
    rw [Finset.sum_attach (Artin.above e v) (fun w => w.relF (inc e) * n),
      ← Finset.sum_mul, hdeg]⟩

theorem eulerPolynomial_induce {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (b : (w : FinPlace L) → w ∈ Artin.above e v → SatakeParameter n) :
    (induce e v hdeg b).eulerPolynomial =
      ∏ w ∈ (Artin.above e v).attach,
        ((b w.1 w.2).eulerPolynomial).comp (X ^ w.1.relF (inc e)) := by
  let := incAlg e
  unfold eulerPolynomial induce eigenvalues
  dsimp only
  rw [Multiset.map_bind, Multiset.prod_bind]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Multiset.map_bind, Multiset.prod_bind]
  induction (b w.1 w.2).1 using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.mul_comp, ih,
      prod_one_sub_nthRootMultiset β (w.1.relF (inc e)) (FinPlace.relF_pos (inc e) w.1)]
    simp [Polynomial.sub_comp, Polynomial.mul_comp]

theorem eulerDen_induce {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (b : (w : FinPlace L) → w ∈ Artin.above e v → SatakeParameter n) (s : ℂ) :
    (induce e v hdeg b).eulerDen v s =
      ∏ w ∈ (Artin.above e v).attach, (b w.1 w.2).eulerDen w.1 s := by
  let := incAlg e
  unfold eulerDen
  rw [eulerPolynomial_induce, eval_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [eval_comp, eval_pow, eval_X,
    FinPlace.absNorm_relF ((Artin.mem_above e v).mp w.2),
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- At rank `n = 1`, `induce` of `ofUnramifiedHecke` agrees with `induceUnramifiedHecke`. -/
theorem induce_ofUnramifiedHecke {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (hψ : ∀ w ∈ Artin.above e v, ψ.Unramified w) :
    letI := incAlg e
    (induce e v hdeg (fun w hw => ofUnramifiedHecke ψ w (hψ w hw))).cast (mul_one _) =
      induceUnramifiedHecke e ψ v hdeg hψ := by
  let := incAlg e
  rw [← eulerPolynomial_inj, eulerPolynomial_cast, eulerPolynomial_induce,
    eulerPolynomial_induceUnramifiedHecke_eq_comp_rankOne]

end SatakeParameter

/-! ### Section 2: All-rank Galois Mackey restriction (`BC_{L/F} ∘ AI_{L/F}`) -/

section MackeyRestriction

private theorem map_pow_nthRootMultiset (c : ℂˣ) (f : ℕ) (hf : 0 < f) :
    (SatakeParameter.nthRootMultiset c f hf).map (fun α : ℂˣ => α ^ f) =
      Multiset.replicate f c := by
  rw [Multiset.eq_replicate]
  refine ⟨by simp [SatakeParameter.card_nthRootMultiset], fun b hb => ?_⟩
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hb
  unfold SatakeParameter.nthRootMultiset at hα
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_pmap.mp hα
  apply Units.ext
  simpa using (Polynomial.mem_nthRoots hf).mp hr

private theorem multiset_prod_pow {R α : Type*} [CommSemiring R]
    (m : Multiset α) (g : α → R) (f : ℕ) :
    (m.map fun a => g a ^ f).prod = (m.map g).prod ^ f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, mul_pow]

/-- Pullback of a place `w ∈ Artin.above e v` along `σ : Gal(L/F)` stays in `Artin.above e v`
(reusing `Automorphic.mem_above_smul` from `HeckeInduction.lean`). -/
theorem mem_above_comap_gal {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (e : F ≤ L) (v : FinPlace F)
    {w : FinPlace L} (hw : w ∈ Artin.above e v)
    (σ : letI := incAlg e; Gal(L/F)) :
    w.comap σ.toRingHom ∈ Artin.above e v := by
  let := incAlg e
  have hsw : σ.symm • w = w.comap σ.toRingHom := rfl
  rw [← hsw]
  exact (mem_above_smul e v σ.symm w).mpr hw

/-- **All-rank Galois Mackey restriction (`BC_{L/F} ∘ AI_{L/F}`)**:
for any finite Galois extension `e : F ≤ L` (abelian or non-abelian), any unramified base place
`v : FinPlace F`, any family `b` of rank-`n` Satake parameters on `Artin.above e v`, and any
`w ∈ Artin.above e v`, base-changing `induce e v hdeg b` to `w` decomposes as the isobaric direct
sum over `σ : Gal(L/F)` of `b (w.comap σ.toRingHom) _`. -/
theorem SatakeParameter.baseChange_induce_eq_finsetDirectSum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank F L)
    {n : ℕ} (b : (u : FinPlace L) → u ∈ Artin.above e v → SatakeParameter n)
    {w : FinPlace L} (hw : w ∈ Artin.above e v) :
    letI := incAlg e
    (SatakeParameter.induce e v hdeg b).baseChange (inc e) w =
      (SatakeParameter.finsetDirectSum (Finset.univ : Finset Gal(L/F)) fun σ =>
        b (w.comap σ.toRingHom) (mem_above_comap_gal e v hw σ)).cast
        (by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
            IsGalois.card_aut_eq_finrank F L]) := by
  let := incAlg e
  rw [← SatakeParameter.eulerPolynomial_inj, SatakeParameter.eulerPolynomial_cast,
    SatakeParameter.eulerPolynomial_finsetDirectSum]
  let f := w.relF (inc e)
  let Φ : Gal(L/F) → FinPlace L := fun σ => w.comap σ.toRingHom
  have hΦ_mem : ∀ σ : Gal(L/F), Φ σ ∈ Artin.above e v := mem_above_comap_gal e v hw
  have hΦ_surj : ∀ u ∈ Artin.above e v, ∃ g : Gal(L/F), Φ g = u := by
    intro u hu
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (K := F) (L := L)
      (((Artin.mem_above e v).mp hw).trans ((Artin.mem_above e v).mp hu).symm)
    exact ⟨g.symm, hg⟩
  have hrelF_eq : ∀ u ∈ Artin.above e v, u.relF (inc e) = f := by
    intro u hu
    obtain ⟨g, rfl⟩ := hΦ_surj u hu
    have hsw : g.symm • w = Φ g := rfl
    rw [← hsw]
    exact FinPlace.relF_smul g.symm w
  have hΦ_mul : ∀ σ g : Gal(L/F), Φ (σ * g) = (Φ σ).comap g.toRingHom := by
    intro σ g
    have hcomp : (σ * g).toRingHom = σ.toRingHom.comp g.toRingHom :=
      RingHom.ext fun _ => rfl
    dsimp only [Φ]
    rw [hcomp, FinPlace.comap_comp]
  let k := (Finset.univ.filter fun σ : Gal(L/F) => Φ σ = w).card
  have hfiber_card : ∀ u ∈ Artin.above e v,
      (Finset.univ.filter fun σ : Gal(L/F) => Φ σ = u).card = k := by
    intro u hu
    obtain ⟨g, rfl⟩ := hΦ_surj u hu
    symm
    refine Finset.card_bij (fun σ _ => σ * g) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, by rw [hΦ_mul, hσ.2]⟩
    · intro σ₁ _ σ₂ _ hEq
      exact mul_right_cancel hEq
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      refine ⟨ρ * g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_right ρ g⟩
      rw [hΦ_mul, hρ.2]
      dsimp only [Φ]
      rw [← FinPlace.comap_comp]
      have hid : g.toRingHom.comp (g⁻¹).toRingHom = RingHom.id L := by
        ext x
        exact AlgEquiv.mul_apply g g⁻¹ x ▸ by simp
      rw [hid, FinPlace.comap_id]
  have hk_eq_f : k = f := by
    have hcard_gal : Fintype.card Gal(L/F) = (Artin.above e v).card * k := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset Gal(L/F))) (t := Artin.above e v) (f := Φ)
        (fun σ _ => hΦ_mem σ)
      rw [Finset.card_univ] at hpart
      rw [hpart, Finset.sum_congr rfl fun u hu => hfiber_card u hu,
        Finset.sum_const, smul_eq_mul]
    have hdeg' : Module.finrank F L = (Artin.above e v).card * f := by
      rw [← hdeg, Finset.sum_congr rfl fun u hu => hrelF_eq u hu,
        Finset.sum_const, smul_eq_mul]
    have hgal_finrank : Fintype.card Gal(L/F) = Module.finrank F L := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F L]
    have hpos : 0 < (Artin.above e v).card := Finset.card_pos.mpr ⟨w, hw⟩
    exact Nat.mul_left_cancel hpos (hcard_gal.symm.trans (hgal_finrank.trans hdeg'))
  have hlhs :
      ((SatakeParameter.induce e v hdeg b).baseChange (inc e) w).eulerPolynomial =
        ∏ u ∈ (Artin.above e v).attach, (b u.1 u.2).eulerPolynomial ^ f := by
    unfold SatakeParameter.eulerPolynomial SatakeParameter.baseChange
      SatakeParameter.pow SatakeParameter.induce SatakeParameter.eigenvalues
    dsimp only
    rw [Multiset.map_bind, Multiset.map_bind, Multiset.prod_bind]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Multiset.map_bind, Multiset.map_bind, Multiset.prod_bind]
    have hfu : u.1.relF (inc e) = f := hrelF_eq u.1 u.2
    have hpos_f : 0 < f := FinPlace.relF_pos (inc e) w
    have hstep :
        (((b u.1 u.2).1.map fun β : ℂˣ =>
          (((SatakeParameter.nthRootMultiset β (u.1.relF (inc e))
            (FinPlace.relF_pos (inc e) u.1)).map fun α : ℂˣ => α ^ f).map
            fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).prod) =
          ((b u.1 u.2).1.map fun β : ℂˣ => (1 - C (β : ℂ) * X) ^ f).prod := by
      congr 1
      refine Multiset.map_congr rfl fun β _ => ?_
      have hrep :
          ((SatakeParameter.nthRootMultiset β (u.1.relF (inc e))
            (FinPlace.relF_pos (inc e) u.1)).map fun α : ℂˣ => α ^ f) =
            Multiset.replicate f β := by
        simpa only [hfu] using map_pow_nthRootMultiset β f hpos_f
      rw [hrep, Multiset.map_replicate, Multiset.prod_replicate]
    exact hstep.trans (multiset_prod_pow (b u.1 u.2).1 (fun β : ℂˣ => 1 - C (β : ℂ) * X) f)
  let Φ_sub : Gal(L/F) → {u // u ∈ Artin.above e v} := fun σ => ⟨Φ σ, hΦ_mem σ⟩
  have hrhs :
      (∏ σ : Gal(L/F), (b (Φ σ) (hΦ_mem σ)).eulerPolynomial) =
        ∏ u ∈ (Artin.above e v).attach, (b u.1 u.2).eulerPolynomial ^ f := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Artin.above e v).attach) (g := Φ_sub)
      (fun σ _ => Finset.mem_attach _ (Φ_sub σ))]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hconst :
        (∏ σ ∈ Finset.univ.filter (fun σ : Gal(L/F) => Φ_sub σ = u),
          (b (Φ σ) (hΦ_mem σ)).eulerPolynomial) =
          ∏ _σ ∈ Finset.univ.filter (fun σ : Gal(L/F) => Φ_sub σ = u),
            (b u.1 u.2).eulerPolynomial := by
      refine Finset.prod_congr rfl fun σ hσ => ?_
      have hEq : Φ_sub σ = u := (Finset.mem_filter.mp hσ).2
      rcases u with ⟨u_val, hu_mem⟩
      have hval : Φ σ = u_val := congrArg Subtype.val hEq
      subst hval
      rfl
    have hflt :
        (Finset.univ.filter fun σ : Gal(L/F) => Φ_sub σ = u) =
          Finset.univ.filter (fun σ : Gal(L/F) => Φ σ = u.1) := by
      ext σ
      simp [Φ_sub, Subtype.ext_iff]
    rw [hconst, Finset.prod_const, hflt, hfiber_card u.1 u.2, hk_eq_f]
  exact hlhs.trans hrhs.symm

/-- Hecke-character specialization of Galois Mackey restriction (`BC_{L/F} ∘ AI_{L/F}`). -/
theorem SatakeParameter.baseChange_induceUnramifiedHecke_eq_finsetDirectSum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank F L)
    (hψ : ∀ u ∈ Artin.above e v, ψ.Unramified u)
    {w : FinPlace L} (hw : w ∈ Artin.above e v) :
    letI := incAlg e
    (SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ).baseChange (inc e) w =
      (SatakeParameter.finsetDirectSum (Finset.univ : Finset Gal(L/F)) fun σ =>
        SatakeParameter.ofUnramifiedHecke (ψ.baseChange σ.toRingHom) w
          ((hψ _ (mem_above_comap_gal e v hw σ)).baseChange rfl)).cast
        (by
          rw [Finset.card_univ, mul_one, ← Nat.card_eq_fintype_card,
            IsGalois.card_aut_eq_finrank F L]) := by
  let := incAlg e
  rw [← SatakeParameter.induce_ofUnramifiedHecke e ψ v hdeg hψ]
  rw [← SatakeParameter.eulerPolynomial_inj]
  have hcast :
      (((SatakeParameter.induce e v hdeg fun u hu =>
          SatakeParameter.ofUnramifiedHecke ψ u (hψ u hu)).cast (mul_one _)).baseChange
        (inc e) w).eulerPolynomial =
        ((SatakeParameter.induce e v hdeg fun u hu =>
          SatakeParameter.ofUnramifiedHecke ψ u (hψ u hu)).baseChange
          (inc e) w).eulerPolynomial := rfl
  rw [hcast,
    SatakeParameter.baseChange_induce_eq_finsetDirectSum e v hdeg
      (fun u hu => SatakeParameter.ofUnramifiedHecke ψ u (hψ u hu)) hw,
    SatakeParameter.eulerPolynomial_cast, SatakeParameter.eulerPolynomial_cast,
    SatakeParameter.eulerPolynomial_finsetDirectSum,
    SatakeParameter.eulerPolynomial_finsetDirectSum]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have heq :
      SatakeParameter.ofUnramifiedHecke ψ (w.comap σ.toRingHom)
        (hψ _ (mem_above_comap_gal e v hw σ)) =
        SatakeParameter.ofUnramifiedHecke (ψ.baseChange σ.toRingHom) w
          ((hψ _ (mem_above_comap_gal e v hw σ)).baseChange rfl) := by
    rw [← SatakeParameter.baseChange_ofUnramifiedHecke σ.toRingHom ψ rfl
      (hψ _ (mem_above_comap_gal e v hw σ))]
    unfold SatakeParameter.baseChange SatakeParameter.pow
    rw [FinPlace.relF_equiv σ.toRingEquiv w]
    apply Subtype.ext
    simp [SatakeParameter.eigenvalues]
  rw [heq]

/-- Local `L`-factor form of Galois Mackey restriction at `w ∣ v`. -/
theorem SatakeParameter.eulerDen_baseChange_induceUnramifiedHecke
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ : CFT.Hecke L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank F L)
    (hψ : ∀ u ∈ Artin.above e v, ψ.Unramified u)
    {w : FinPlace L} (hw : w ∈ Artin.above e v) (s : ℂ) :
    letI := incAlg e
    ((SatakeParameter.induceUnramifiedHecke e ψ v hdeg hψ).baseChange (inc e) w).eulerDen w s =
      ∏ σ : Gal(L/F), (ψ.baseChange σ.toRingHom).eulerDen w s := by
  let := incAlg e
  rw [SatakeParameter.baseChange_induceUnramifiedHecke_eq_finsetDirectSum e ψ v hdeg hψ hw,
    SatakeParameter.eulerDen_cast, SatakeParameter.eulerDen_finsetDirectSum]
  refine Finset.prod_congr rfl fun σ _ => ?_
  exact SatakeParameter.eulerDen_ofUnramifiedHecke _ w _ s

end MackeyRestriction

/-! ### Section 3: Global base-change kernel and all-rank Hecke principal-series descent fiber -/

section BaseChangeKernel

/-- Subgroup of finite-order Hecke characters of `F` whose idèle-norm base change to `L` is
trivial. Generalizes `CFT.Descent.ann χ` (defined for cyclic kernel fields `L = χ.H`) to arbitrary
extensions `e : F ≤ L`. -/
def heckeBaseChangeKer {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) : Subgroup (CFT.Hecke F) :=
  (CFT.Hecke.baseChangeHom (inc e)).ker

@[simp] theorem mem_heckeBaseChangeKer {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (e : F ≤ L) {ψ : CFT.Hecke F} :
    ψ ∈ heckeBaseChangeKer e ↔ ψ.baseChange (inc e) = 1 := Iff.rfl

/-- Agreement with `CFT.Descent.ann χ` when `L = χ.H` is the cyclic kernel field of `χ`. -/
theorem heckeBaseChangeKer_eq_descentAnn
    {F : IntermediateField ℚ ℂ} [NumberField F] (χ : CFT.GalChar F) :
    heckeBaseChangeKer χ.le_H = CFT.Descent.ann χ := by
  ext ψ
  exact (CFT.Descent.mem_ann (χ := χ) (ψ := ψ)).symm

theorem galChar_mem_ann_GKrel_iff {F L : IntermediateField ℚ ℂ}
    (e : F ≤ L) (χ : CFT.GalChar F) :
    χ ∈ CFT.Char.ann (GKrel F L) ↔ χ.baseChange e = 1 := by
  rw [CFT.Char.mem_ann]
  constructor
  · intro h
    exact CFT.Char.ext fun g =>
      h (show Subgroup.inclusion (GK_antitone e) g ∈ GKrel F L from g.prop)
  · intro h g hg
    exact DFunLike.congr_fun h ⟨g.1, hg⟩

/-- Artin-reciprocity identification between Galois characters of `F` trivial on `GKrel F L` and
`heckeBaseChangeKer e` for any extension `e : F ≤ L`. -/
def annGKrelEquivHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L] (e : F ≤ L) :
    CFT.Char.ann (GKrel F L) ≃* heckeBaseChangeKer e := by
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  refine
    { toFun := fun χ => ⟨CFT.GalChar.hecke χ.1, ?_⟩
      invFun := fun ψ => ⟨ψ.1.galois, ?_⟩
      left_inv := fun χ => Subtype.ext (CFT.GalChar.galois_hecke χ.1)
      right_inv := fun ψ => Subtype.ext ψ.1.hecke_galois
      map_mul' := fun a b => Subtype.ext (CFT.GalChar.hecke_mul a.1 b.1) }
  · rw [mem_heckeBaseChangeKer, ← CFT.GalChar.hecke_baseChange χ.1 e,
      (galChar_mem_ann_GKrel_iff e χ.1).mp χ.2, CFT.GalChar.hecke_one]
  · rw [galChar_mem_ann_GKrel_iff e]
    apply CFT.GalChar.injective_hecke
    rw [CFT.GalChar.hecke_baseChange ψ.1.galois e, ψ.1.hecke_galois,
      (mem_heckeBaseChangeKer e).mp ψ.2, CFT.GalChar.hecke_one]

/-- **Global Artin-reciprocity isomorphism for the Hecke base-change kernel**:
for any finite Galois extension `e : F ≤ L` (abelian or non-abelian), characters of `Gal(L/F)`
correspond canonically and multiplicatively to finite-order Hecke characters of `F` trivial under
base change to `L`. -/
def galCharEquivHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    letI := incAlg e
    (Gal(L/F) →* (↥qbar)ˣ) ≃* heckeBaseChangeKer e := by
  let := incAlg e
  haveI : (GKrel F L).Normal := (normal_GKrel_iff e).mpr inferInstance
  let hquot : (Gal(L/F) →* (↥qbar)ˣ) ≃* (GK F ⧸ GKrel F L →* (↥qbar)ˣ) :=
    { toFun := fun η => η.comp (galRelEquiv e).toMonoidHom
      invFun := fun φ => φ.comp (galRelEquiv e).symm.toMonoidHom
      left_inv := fun η => MonoidHom.ext fun g => congrArg η ((galRelEquiv e).apply_symm_apply g)
      right_inv := fun φ => MonoidHom.ext fun q => congrArg φ ((galRelEquiv e).symm_apply_apply q)
      map_mul' := fun _ _ => MonoidHom.ext fun _ => rfl }
  exact hquot.trans ((CFT.Char.dualEquiv isOpen_GKrel).trans (annGKrelEquivHeckeBaseChangeKer e))

/-- For any finite Galois extension `e : F ≤ L` (abelian or non-abelian), the cardinality of
`heckeBaseChangeKer e` equals the cardinality of the abelianization `Abelianization Gal(L/F)`. -/
theorem card_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    letI := incAlg e
    Nat.card (heckeBaseChangeKer e) = Nat.card (Abelianization Gal(L/F)) := by
  let := incAlg e
  have : Finite (Abelianization Gal(L/F)) :=
    Finite.of_surjective (Abelianization.of : Gal(L/F) →* Abelianization Gal(L/F))
      QuotientGroup.mk_surjective
  rw [← Nat.card_congr (galCharEquivHeckeBaseChangeKer e).toEquiv,
    Nat.card_congr (Abelianization.lift (G := Gal(L/F)) (A := (↥qbar)ˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Abelianization Gal(L/F)) qbar]

/-- For any finite Galois extension `e : F ≤ L` (abelian or non-abelian), `heckeBaseChangeKer e` is
finite. -/
theorem finite_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    Finite (heckeBaseChangeKer e) := by
  let := incAlg e
  have : Finite (Abelianization Gal(L/F)) :=
    Finite.of_surjective (Abelianization.of : Gal(L/F) →* Abelianization Gal(L/F))
      QuotientGroup.mk_surjective
  apply Nat.finite_of_card_ne_zero
  rw [card_heckeBaseChangeKer e]
  exact Nat.card_pos.ne'

noncomputable instance fintypeHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    Fintype (heckeBaseChangeKer e) :=
  @Fintype.ofFinite (heckeBaseChangeKer e) (finite_heckeBaseChangeKer e)

/-- When `Gal(L/F)` is abelian, `Nat.card (heckeBaseChangeKer e) = Module.finrank F L`. -/
theorem card_heckeBaseChangeKer_of_abelian
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)] :
    letI := incAlg e
    Nat.card (heckeBaseChangeKer e) = Module.finrank F L := by
  let := incAlg e
  let eAb : Abelianization Gal(L/F) ≃ Gal(L/F) :=
    { toFun := Abelianization.lift (MonoidHom.id Gal(L/F))
      invFun := Abelianization.of
      left_inv := fun x => QuotientGroup.induction_on x fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_heckeBaseChangeKer e, Nat.card_congr eAb, IsGalois.card_aut_eq_finrank F L]

@[simp] theorem card_fintype_heckeBaseChangeKer_of_abelian
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)] :
    letI := incAlg e
    Fintype.card (heckeBaseChangeKer e) = Module.finrank F L := by
  let := incAlg e
  rw [← Nat.card_eq_fintype_card, card_heckeBaseChangeKer_of_abelian e]

/-- Every character in `heckeBaseChangeKer e` of an arbitrary extension `e : F ≤ L` is
automatically unramified at every base place `v : FinPlace F` that is unramified in `L / F`
(`∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L`). -/
theorem unramified_of_mem_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    (χ : heckeBaseChangeKer e) :
    χ.1.Unramified v := by
  let := incAlg e
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  have hsum_relDeg :
      ∑ w ∈ Artin.above e v, (Place.fin w).relDeg (inc e) = Module.finrank F L := by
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
  have hle : ∀ w ∈ Artin.above e v, w.relF (inc e) ≤ (Place.fin w).relDeg (inc e) := by
    intro w hw
    rw [FinPlace.relDeg_fin]
    have he_pos : 0 < w.relE (inc e) := by
      have he := FinPlace.e_eq ((Artin.mem_above e v).mp hw)
      have hw_pos : 0 < w.e := w.e_pos
      rw [he] at hw_pos
      exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hw_pos.ne')
    exact Nat.le_mul_of_pos_left _ he_pos
  have hall_eq : ∀ w ∈ Artin.above e v, w.relF (inc e) = (Place.fin w).relDeg (inc e) :=
    (Finset.sum_eq_sum_iff_of_le hle).mp (hdeg.trans hsum_relDeg.symm)
  let ι := Arith.pointAt v
  let w₀ := Local.finPlace L ι
  have hw₀_comap : w₀.comap (inc e) = v :=
    (Local.comap_finPlace ι e).trans (Arith.finPlace_pointAt v)
  have hw₀_mem : w₀ ∈ Artin.above e v := (Artin.mem_above e v).mpr hw₀_comap
  have hw₀_relE : w₀.relE (inc e) = 1 := by
    have hEq := hall_eq w₀ hw₀_mem
    rw [FinPlace.relDeg_fin] at hEq
    exact Nat.mul_right_cancel (FinPlace.relF_pos (inc e) w₀)
      (by simpa only [one_mul] using hEq.symm)
  have hinert_le : Arith.inertiaAt F ι ≤ GKrel F L :=
    (Arith.inertiaAt_le_GKrel_iff e ι).mpr hw₀_relE
  have hker_le : GKrel F L ≤ χ.1.galois.ker :=
    ((annGKrelEquivHeckeBaseChangeKer e).symm χ).2
  have hgal_unram : χ.1.galois.IsUnramified v := hinert_le.trans hker_le
  exact ((CFT.Hecke.match_galois χ.1).isUnramified_iff v).mp hgal_unram

private theorem exists_perm_char_eq_of_pointwise_sum_eq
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
        exists_perm_char_eq_of_pointwise_sum_eq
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

private theorem eventually_unramified_comap_primes
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ : CFT.Hecke F) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ w : FinPlace L, w.resPrime = p → ψ.Unramified (w.comap (inc e)) := by
  have hfin : {v : FinPlace F | ¬ ψ.Unramified v}.Finite :=
    Filter.eventually_cofinite.mp ψ.eventually_unramified
  rw [Filter.eventually_cofinite]
  refine (hfin.image FinPlace.resPrime).subset ?_
  intro p hp
  by_contra hnot
  apply hp
  intro w hw
  by_contra hram
  apply hnot
  refine ⟨w.comap (inc e), hram, ?_⟩
  rw [FinPlace.resPrime_comap (inc e) w, hw]

/-- **All-rank Hecke principal-series global base-change descent fiber equivalence**:
for any extension of number fields `e : F ≤ L`, any rank `n : ℕ`, and any `n`-tuples of
finite-order Hecke characters `ψ, φ : Fin n → CFT.Hecke F`, the base-changed rank-`n` unramified
Satake parameters of `⨁_j ψ_j` and `⨁_j φ_j` over `L` (`SatakeParameter.baseChange`) agree above
all but finitely many rational primes (`∀ᶠ p : Nat.Primes in cofinite`) if and only if there exist
a global Weyl permutation `π : Equiv.Perm (Fin n)` and kernel characters
`χ : Fin n → heckeBaseChangeKer e` such that `φ j = (χ j).1 * ψ (π j)` for all `j : Fin n`. -/
theorem finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) {n : ℕ} (ψ φ : Fin n → CFT.Hecke F) :
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (w : FinPlace L), w.resPrime = p →
        ∀ (h₁ : ∀ j : Fin n, (ψ j).Unramified (w.comap (inc e)))
          (h₂ : ∀ j : Fin n, (φ j).Unramified (w.comap (inc e))),
          (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (ψ j) (w.comap (inc e)) (h₁ j)).baseChange
              (inc e) w =
            (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (φ j) (w.comap (inc e)) (h₂ j)).baseChange
              (inc e) w) ↔
      ∃ (π : Equiv.Perm (Fin n)) (χ : Fin n → heckeBaseChangeKer e),
        ∀ j : Fin n, φ j = (χ j).1 * ψ (π j) := by
  constructor
  · intro heq
    have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
    have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
    have : Local.FrobeniusDensity := Local.FrobeniusDensity.assemblyStep
    let α : Fin n → CFT.GalChar L := fun j => ((ψ j).baseChange (inc e)).galois
    let β : Fin n → CFT.GalChar L := fun j => ((φ j).baseChange (inc e)).galois
    have hunram₁ : ∀ᶠ p : Nat.Primes in cofinite,
        ∀ (j : Fin n) (w : FinPlace L), w.resPrime = p → (ψ j).Unramified (w.comap (inc e)) :=
      Filter.eventually_all.mpr fun j => eventually_unramified_comap_primes e (ψ j)
    have hunram₂ : ∀ᶠ p : Nat.Primes in cofinite,
        ∀ (j : Fin n) (w : FinPlace L), w.resPrime = p → (φ j).Unramified (w.comap (inc e)) :=
      Filter.eventually_all.mpr fun j => eventually_unramified_comap_primes e (φ j)
    have hmatch₁ : ∀ᶠ p : Nat.Primes in cofinite,
        ∀ (j : Fin n) (ι : qbar →+* Local.Qpbar p),
          CFT.FrobMatch (α j) ((ψ j).baseChange (inc e)) ι :=
      Filter.eventually_all.mpr fun j =>
        CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois ((ψ j).baseChange (inc e)))
    have hmatch₂ : ∀ᶠ p : Nat.Primes in cofinite,
        ∀ (j : Fin n) (ι : qbar →+* Local.Qpbar p),
          CFT.FrobMatch (β j) ((φ j).baseChange (inc e)) ι :=
      Filter.eventually_all.mpr fun j =>
        CFT.match_iff_frobMatch.mp (CFT.Hecke.match_galois ((φ j).baseChange (inc e)))
    let P : Nat.Primes → Prop := fun p =>
      (∀ (j : Fin n) (w : FinPlace L), w.resPrime = p → (ψ j).Unramified (w.comap (inc e))) ∧
      (∀ (j : Fin n) (w : FinPlace L), w.resPrime = p → (φ j).Unramified (w.comap (inc e))) ∧
      (∀ (j : Fin n) (ι : qbar →+* Local.Qpbar p),
        CFT.FrobMatch (α j) ((ψ j).baseChange (inc e)) ι) ∧
      (∀ (j : Fin n) (ι : qbar →+* Local.Qpbar p),
        CFT.FrobMatch (β j) ((φ j).baseChange (inc e)) ι) ∧
      (∀ (w : FinPlace L), w.resPrime = p →
        ∀ (h₁ : ∀ j : Fin n, (ψ j).Unramified (w.comap (inc e)))
          (h₂ : ∀ j : Fin n, (φ j).Unramified (w.comap (inc e))),
          (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (ψ j) (w.comap (inc e)) (h₁ j)).baseChange
              (inc e) w =
            (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (φ j) (w.comap (inc e)) (h₂ j)).baseChange
              (inc e) w)
    have hP : ∀ᶠ p : Nat.Primes in cofinite, P p := by
      filter_upwards [hunram₁, hunram₂, hmatch₁, hmatch₂, heq] with p h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    have hpointwise : ∀ τ : GK L,
        ∑ j : Fin n, (α j τ : qbar) = ∑ j : Fin n, (β j τ : qbar) := by
      intro τ
      let U : Subgroup (GK L) := (⨅ j : Fin n, (α j).ker) ⊓ (⨅ j : Fin n, (β j).ker)
      have hU_open : IsOpen (U : Set (GK L)) := by
        have hset : (U : Set (GK L)) =
            (⋂ j : Fin n, ((α j).ker : Set (GK L))) ∩
              (⋂ j : Fin n, ((β j).ker : Set (GK L))) := by
          ext g; simp [U]
        rw [hset]
        exact (isOpen_iInter_of_finite fun j => (α j).isOpen_ker).inter
          (isOpen_iInter_of_finite fun j => (β j).isOpen_ker)
      let W : Set (GK L) := {g : GK L | g * τ ∈ U}
      have hW_open : IsOpen W := by
        change IsOpen ((fun g : GK L => g * τ) ⁻¹' (U : Set (GK L)))
        exact hU_open.preimage (continuous_id.mul continuous_const)
      have hτ_mem : τ⁻¹ ∈ W := by
        show τ⁻¹ * τ ∈ U
        rw [inv_mul_cancel]
        exact U.one_mem
      obtain ⟨g, ⟨hgW, ⟨p, hpP, ι, _hbot, hgFrob⟩⟩⟩ :=
        mem_closure_iff.mp (Local.FrobeniusDensity.dense L P hP τ⁻¹) W hW_open hτ_mem
      let w := Local.finPlace L ι
      have hw_p : w.resPrime = p := Subtype.ext (Local.resPrime_finPlace L ι)
      have h₁_w : ∀ j : Fin n, (ψ j).Unramified (w.comap (inc e)) := fun j => hpP.1 j w hw_p
      have h₂_w : ∀ j : Fin n, (φ j).Unramified (w.comap (inc e)) := fun j => hpP.2.1 j w hw_p
      have hSatEq := hpP.2.2.2.2 w hw_p h₁_w h₂_w
      have hpoly := congrArg SatakeParameter.eulerPolynomial hSatEq
      simp only [SatakeParameter.baseChange_finsetDirectSum,
        SatakeParameter.eulerPolynomial_finsetDirectSum,
        SatakeParameter.baseChange_ofUnramifiedHecke (inc e) _ rfl] at hpoly
      simp only [SatakeParameter.eulerPolynomial, SatakeParameter.ofUnramifiedHecke,
        SatakeParameter.eigenvalues, Multiset.map_singleton, Multiset.prod_singleton,
        Units.val_mk0] at hpoly
      have hcoeff := congrArg (fun P_poly : Polynomial ℂ => - P_poly.coeff 1) hpoly
      rw [coeff_one_prod_one_sub_C_mul_X, coeff_one_prod_one_sub_C_mul_X,
        neg_neg, neg_neg] at hcoeff
      have hsum_eul :
          (∑ j : Fin n, ((ψ j).baseChange (inc e)).euler w) =
            ∑ j : Fin n, ((φ j).baseChange (inc e)).euler w := by
        apply (algebraMap qbar ℂ).injective
        rw [map_sum, map_sum]
        exact hcoeff
      obtain ⟨s, hs, hgs⟩ := (Local.isGeoFrobK_iff L ι).mp hgFrob
      have heval_char : ∀ (χ_g : CFT.GalChar L) (η_h : CFT.Hecke L),
          η_h.Unramified w → CFT.FrobMatch χ_g η_h ι → g * τ ∈ χ_g.ker →
            (χ_g τ : qbar) = η_h.euler w := by
        intro χ_g η_h hη_unram hfm hker
        have hg_val : χ_g g = (η_h.euler w)⁻¹ := hgs ▸ (hfm.at_frob hs)
        have hgτ : χ_g (g * τ) = 1 := hker
        rw [map_mul, hg_val] at hgτ
        have heul_ne : η_h.euler w ≠ 0 := η_h.euler_ne_zero.mpr hη_unram
        calc
          (χ_g τ : qbar) = (η_h.euler w * (η_h.euler w)⁻¹) * χ_g τ := by
            rw [mul_inv_cancel₀ heul_ne, one_mul]
          _ = η_h.euler w * ((η_h.euler w)⁻¹ * χ_g τ) := mul_assoc ..
          _ = η_h.euler w * 1 := by rw [hgτ]
          _ = η_h.euler w := mul_one _
      have hα_val : ∀ j : Fin n, (α j τ : qbar) = ((ψ j).baseChange (inc e)).euler w := fun j =>
        heval_char (α j) ((ψ j).baseChange (inc e)) ((h₁_w j).baseChange rfl)
          (hpP.2.2.1 j ι) ((Subgroup.mem_iInf.mp hgW.1) j)
      have hβ_val : ∀ j : Fin n, (β j τ : qbar) = ((φ j).baseChange (inc e)).euler w := fun j =>
        heval_char (β j) ((φ j).baseChange (inc e)) ((h₂_w j).baseChange rfl)
          (hpP.2.2.2.1 j ι) ((Subgroup.mem_iInf.mp hgW.2) j)
      simp_rw [hα_val, hβ_val]
      exact hsum_eul
    obtain ⟨π, hπ⟩ := exists_perm_char_eq_of_pointwise_sum_eq α β hpointwise
    have hbc_eq : ∀ j : Fin n, (φ j).baseChange (inc e) = (ψ (π j)).baseChange (inc e) :=
      fun j => CFT.heckeEquiv.symm.injective (hπ j)
    refine ⟨π, fun j => ⟨φ j * (ψ (π j))⁻¹, ?_⟩, fun j => by group⟩
    rw [mem_heckeBaseChangeKer]
    change (CFT.Hecke.baseChangeHom (inc e)) (φ j * (ψ (π j))⁻¹) = 1
    rw [map_mul, map_inv]
    change (φ j).baseChange (inc e) * ((ψ (π j)).baseChange (inc e))⁻¹ = 1
    rw [hbc_eq j, mul_inv_cancel]
  · rintro ⟨π, χ, hφ⟩
    have hbc_eq : ∀ j : Fin n, (φ j).baseChange (inc e) = (ψ (π j)).baseChange (inc e) := by
      intro j
      rw [hφ j]
      change (CFT.Hecke.baseChangeHom (inc e)) ((χ j).1 * ψ (π j)) = _
      rw [map_mul]
      change (χ j).1.baseChange (inc e) * (ψ (π j)).baseChange (inc e) = _
      rw [(mem_heckeBaseChangeKer e).mp (χ j).2, one_mul]
    refine Filter.Eventually.of_forall fun _p w _ h₁ h₂ => ?_
    rw [← SatakeParameter.eulerPolynomial_inj]
    simp only [SatakeParameter.baseChange_finsetDirectSum,
      SatakeParameter.eulerPolynomial_finsetDirectSum,
      SatakeParameter.baseChange_ofUnramifiedHecke (inc e) _ rfl]
    have hcongr :
        (∏ j : Fin n,
          (SatakeParameter.ofUnramifiedHecke ((φ j).baseChange (inc e)) w
            ((h₂ j).baseChange rfl)).eulerPolynomial) =
          ∏ j : Fin n,
            (SatakeParameter.ofUnramifiedHecke ((ψ (π j)).baseChange (inc e)) w
              ((h₁ (π j)).baseChange rfl)).eulerPolynomial := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp_rw [hbc_eq j]
    rw [hcongr]
    exact (Equiv.prod_comp π fun j =>
      (SatakeParameter.ofUnramifiedHecke ((ψ j).baseChange (inc e)) w
        ((h₁ j).baseChange rfl)).eulerPolynomial).symm

/-- Galois-character parameterization of the all-rank Hecke principal-series base-change descent
fiber for any finite Galois extension `e : F ≤ L`. -/
theorem finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff_galChar
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    {n : ℕ} (ψ φ : Fin n → CFT.Hecke F) :
    letI := incAlg e
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (w : FinPlace L), w.resPrime = p →
        ∀ (h₁ : ∀ j : Fin n, (ψ j).Unramified (w.comap (inc e)))
          (h₂ : ∀ j : Fin n, (φ j).Unramified (w.comap (inc e))),
          (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (ψ j) (w.comap (inc e)) (h₁ j)).baseChange
              (inc e) w =
            (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin n)) fun j =>
              SatakeParameter.ofUnramifiedHecke (φ j) (w.comap (inc e)) (h₂ j)).baseChange
              (inc e) w) ↔
      ∃ (π : Equiv.Perm (Fin n)) (η : Fin n → (Gal(L/F) →* (↥qbar)ˣ)),
        ∀ j : Fin n, φ j = (galCharEquivHeckeBaseChangeKer e (η j)).1 * ψ (π j) := by
  let := incAlg e
  rw [finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff e ψ φ]
  constructor
  · rintro ⟨π, χ, h⟩
    exact ⟨π, fun j => (galCharEquivHeckeBaseChangeKer e).symm (χ j), fun j => by simp [h j]⟩
  · rintro ⟨π, η, h⟩
    exact ⟨π, fun j => galCharEquivHeckeBaseChangeKer e (η j), h⟩

/-- **Rank-one base-change descent fiber equivalence** (`n = 1` specialization, expressed directly
via `SatakeParameter.baseChange` on `SatakeParameter.ofUnramifiedHecke`). -/
theorem ofUnramifiedHecke_baseChange_eventually_eq_iff
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) (ψ₁ ψ₂ : CFT.Hecke F) :
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (w : FinPlace L), w.resPrime = p →
        ∀ (h₁ : ψ₁.Unramified (w.comap (inc e)))
          (h₂ : ψ₂.Unramified (w.comap (inc e))),
          (SatakeParameter.ofUnramifiedHecke ψ₁ (w.comap (inc e)) h₁).baseChange (inc e) w =
            (SatakeParameter.ofUnramifiedHecke ψ₂ (w.comap (inc e)) h₂).baseChange (inc e) w) ↔
      ∃ χ : heckeBaseChangeKer e, ψ₂ = χ.1 * ψ₁ := by
  have hfin1 := finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff e
    (fun _ : Fin 1 => ψ₁) (fun _ : Fin 1 => ψ₂)
  have hsat_iff :
      ∀ (w : FinPlace L)
        (h₁ : ∀ _ : Fin 1, ψ₁.Unramified (w.comap (inc e)))
        (h₂ : ∀ _ : Fin 1, ψ₂.Unramified (w.comap (inc e))),
        ((SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin 1)) fun j =>
            SatakeParameter.ofUnramifiedHecke ψ₁ (w.comap (inc e)) (h₁ j)).baseChange (inc e) w =
          (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin 1)) fun j =>
            SatakeParameter.ofUnramifiedHecke ψ₂ (w.comap (inc e)) (h₂ j)).baseChange (inc e) w) ↔
          (SatakeParameter.ofUnramifiedHecke ψ₁ (w.comap (inc e)) (h₁ 0)).baseChange (inc e) w =
            (SatakeParameter.ofUnramifiedHecke ψ₂ (w.comap (inc e)) (h₂ 0)).baseChange (inc e) w := by
    intro w h₁ h₂
    rw [← SatakeParameter.eulerPolynomial_inj, ← SatakeParameter.eulerPolynomial_inj,
      SatakeParameter.baseChange_finsetDirectSum, SatakeParameter.baseChange_finsetDirectSum,
      SatakeParameter.eulerPolynomial_finsetDirectSum,
      SatakeParameter.eulerPolynomial_finsetDirectSum,
      Fin.prod_univ_one, Fin.prod_univ_one]
  constructor
  · intro heq
    have heq' :
        ∀ᶠ p : Nat.Primes in cofinite,
          ∀ (w : FinPlace L), w.resPrime = p →
            ∀ (h₁ : ∀ _ : Fin 1, ψ₁.Unramified (w.comap (inc e)))
              (h₂ : ∀ _ : Fin 1, ψ₂.Unramified (w.comap (inc e))),
              (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin 1)) fun j =>
                  SatakeParameter.ofUnramifiedHecke ψ₁ (w.comap (inc e)) (h₁ j)).baseChange
                  (inc e) w =
                (SatakeParameter.finsetDirectSum (Finset.univ : Finset (Fin 1)) fun j =>
                  SatakeParameter.ofUnramifiedHecke ψ₂ (w.comap (inc e)) (h₂ j)).baseChange
                  (inc e) w := by
      filter_upwards [heq] with p hp w hw h₁ h₂
      exact (hsat_iff w h₁ h₂).mpr (hp w hw (h₁ 0) (h₂ 0))
    obtain ⟨_π, χ, hχ⟩ := hfin1.mp heq'
    exact ⟨χ 0, hχ 0⟩
  · rintro ⟨χ, hχ⟩
    have heq' := hfin1.mpr ⟨Equiv.refl (Fin 1), fun _ => χ, fun _ => hχ⟩
    filter_upwards [heq'] with p hp w hw h₁ h₂
    exact (hsat_iff w (fun _ => h₁) (fun _ => h₂)).mp (hp w hw (fun _ => h₁) (fun _ => h₂))

/-- Galois-character parameterization of the rank-one base-change descent fiber. -/
theorem ofUnramifiedHecke_baseChange_eventually_eq_iff_galChar
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    (ψ₁ ψ₂ : CFT.Hecke F) :
    letI := incAlg e
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (w : FinPlace L), w.resPrime = p →
        ∀ (h₁ : ψ₁.Unramified (w.comap (inc e)))
          (h₂ : ψ₂.Unramified (w.comap (inc e))),
          (SatakeParameter.ofUnramifiedHecke ψ₁ (w.comap (inc e)) h₁).baseChange (inc e) w =
            (SatakeParameter.ofUnramifiedHecke ψ₂ (w.comap (inc e)) h₂).baseChange (inc e) w) ↔
      ∃ η : Gal(L/F) →* (↥qbar)ˣ,
        ψ₂ = (galCharEquivHeckeBaseChangeKer e η).1 * ψ₁ := by
  let := incAlg e
  rw [ofUnramifiedHecke_baseChange_eventually_eq_iff e ψ₁ ψ₂]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨(galCharEquivHeckeBaseChangeKer e).symm χ, by simp⟩
  · rintro ⟨η, rfl⟩
    exact ⟨galCharEquivHeckeBaseChangeKer e η, rfl⟩

end BaseChangeKernel

/-! ### Section 4: All-rank abelian projection formula and Rankin–Selberg twist factorization -/

section AbelianProjection

private theorem localPoly_ind_one_eq_prod_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F) :
    (∏ w ∈ Artin.above e v, (1 - X ^ w.relF (inc e) : Polynomial qbar)) =
      ∏ χ : heckeBaseChangeKer e, (1 - C (χ.1.euler v) * X) := by
  let := incAlg e
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  let γ : heckeBaseChangeKer e → CFT.GalChar F := fun χ => χ.1.galois
  have hγ_bc : ∀ χ : heckeBaseChangeKer e, (γ χ).baseChange e = (1 : CFT.GalChar L) := by
    intro χ
    apply CFT.GalChar.injective_hecke
    rw [CFT.GalChar.hecke_baseChange (γ χ) e, χ.1.hecke_galois,
      (mem_heckeBaseChangeKer e).mp χ.2, CFT.GalChar.hecke_one]
  have hγ_inj : Function.Injective γ := fun a b hab =>
    Subtype.ext (CFT.heckeEquiv.symm.injective hab)
  have hchar :
      (((1 : CFT.GalChar L).toArtin).ind e).character =
        ∑ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)), ((γ χ).toArtin).character := by
    rw [Artin.character_ind_sum e γ (1 : CFT.GalChar L) hγ_bc hγ_inj
      (card_fintype_heckeBaseChangeKer_of_abelian e)]
    ext g
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [CFT.Char.toArtin_character]
  have hmult := (Artin.isMultiplicative_localPoly v).of_sum
    (Finset.univ : Finset (heckeBaseChangeKer e)) (fun χ => (γ χ).toArtin) hchar
  have hlhs :
      (((1 : CFT.GalChar L).toArtin).ind e).localPoly v =
        ∏ w ∈ Artin.above e v, (1 - X ^ w.relF (inc e) : Polynomial qbar) := by
    rw [Artin.localPoly_ind e v ((1 : CFT.GalChar L).toArtin)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hone : (1 : CFT.GalChar L).atPrime w = 1 := by
      have hm : CFT.Match (1 : CFT.GalChar L) (1 : CFT.Hecke L) := CFT.Match.one
      rw [← hm.euler_eq_atPrime w, CFT.Hecke.euler_one]
    rw [Artin.localPoly_char, hone, C_1, one_mul,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hrhs :
      (∏ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)), ((γ χ).toArtin).localPoly v) =
        ∏ χ : heckeBaseChangeKer e, (1 - C (χ.1.euler v) * X) := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    rw [Artin.localPoly_char, ← (CFT.Hecke.match_galois χ.1).euler_eq_atPrime v]
  exact hlhs.symm.trans (hmult.trans hrhs)

private theorem finset_prod_comp {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (q : Polynomial ℂ) :
    (∏ i ∈ s, f i).comp q = ∏ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

private theorem multiset_finset_prod_comm {α β R : Type*} [CommMonoid R]
    (m : Multiset α) (s : Finset β) (f : α → β → R) :
    (∏ b ∈ s, (m.map fun a => f a b).prod) =
      (m.map fun a => ∏ b ∈ s, f a b).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]

/-- Inverse local Euler polynomial form of the all-rank abelian projection formula. -/
theorem SatakeParameter.eulerPolynomial_baseChange_comp_prod_above_eq_prod_twists
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (a : SatakeParameter n) :
    (∏ w ∈ Artin.above e v,
        ((a.baseChange (inc e) w).eulerPolynomial).comp (X ^ w.relF (inc e))) =
      ∏ χ : heckeBaseChangeKer e,
        (a.twistHecke χ.1 v (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).eulerPolynomial := by
  have hbase_qbar := localPoly_ind_one_eq_prod_heckeBaseChangeKer e v
  have hbase_C := congrArg (Polynomial.map (algebraMap qbar ℂ)) hbase_qbar
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C] at hbase_C
  have hsingle : ∀ α : ℂˣ,
      (∏ w ∈ Artin.above e v,
          (1 - C ((α : ℂ) ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ)) =
        ∏ χ : heckeBaseChangeKer e,
          (1 - C (((χ.1.euler v : qbar) : ℂ) * (α : ℂ)) * X : Polynomial ℂ) := by
    intro α
    have hcomp := congrArg (fun P : Polynomial ℂ => P.comp (C (α : ℂ) * X)) hbase_C
    rw [finset_prod_comp, finset_prod_comp] at hcomp
    have hl :
        (∏ w ∈ Artin.above e v,
            ((1 - X ^ w.relF (inc e) : Polynomial ℂ).comp (C (α : ℂ) * X))) =
          ∏ w ∈ Artin.above e v,
            (1 - C ((α : ℂ) ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      simp [Polynomial.sub_comp, Polynomial.pow_comp, mul_pow, C_pow]
    have hr :
        (∏ χ : heckeBaseChangeKer e,
            ((1 - C ((χ.1.euler v : qbar) : ℂ) * X : Polynomial ℂ).comp (C (α : ℂ) * X))) =
          ∏ χ : heckeBaseChangeKer e,
            (1 - C (((χ.1.euler v : qbar) : ℂ) * (α : ℂ)) * X : Polynomial ℂ) := by
      refine Finset.prod_congr rfl fun χ _ => ?_
      simp [Polynomial.sub_comp, Polynomial.mul_comp, mul_assoc]
    exact hl.symm.trans (hcomp.trans hr)
  have hlhs_expand :
      (∏ w ∈ Artin.above e v,
          ((a.baseChange (inc e) w).eulerPolynomial).comp (X ^ w.relF (inc e))) =
        (a.1.map fun α : ℂˣ =>
          ∏ w ∈ Artin.above e v,
            (1 - C ((α : ℂ) ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ)).prod := by
    have hfactor : ∀ w : FinPlace L,
        ((a.baseChange (inc e) w).eulerPolynomial).comp (X ^ w.relF (inc e)) =
          (a.1.map fun α : ℂˣ =>
            (1 - C ((α : ℂ) ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ)).prod := by
      intro w
      unfold SatakeParameter.eulerPolynomial SatakeParameter.baseChange
        SatakeParameter.pow SatakeParameter.eigenvalues
      dsimp only
      induction a.1 using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp,
          ih, Multiset.map_cons, Multiset.prod_cons]
        simp [Polynomial.sub_comp, Polynomial.mul_comp]
    simp_rw [hfactor]
    exact multiset_finset_prod_comm a.1 (Artin.above e v) _
  have hrhs_expand :
      (∏ χ : heckeBaseChangeKer e,
          (a.twistHecke χ.1 v
            (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).eulerPolynomial) =
        (a.1.map fun α : ℂˣ =>
          ∏ χ : heckeBaseChangeKer e,
            (1 - C (((χ.1.euler v : qbar) : ℂ) * (α : ℂ)) * X : Polynomial ℂ)).prod := by
    have hfactor : ∀ χ : heckeBaseChangeKer e,
        (a.twistHecke χ.1 v
          (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).eulerPolynomial =
          (a.1.map fun α : ℂˣ =>
            (1 - C (((χ.1.euler v : qbar) : ℂ) * (α : ℂ)) * X : Polynomial ℂ)).prod := by
      intro χ
      unfold SatakeParameter.eulerPolynomial SatakeParameter.twistHecke
        SatakeParameter.twist SatakeParameter.eigenvalues
      dsimp only
      rw [Multiset.map_map]
      rfl
    simp_rw [hfactor]
    exact multiset_finset_prod_comm a.1 Finset.univ _
  rw [hlhs_expand, hrhs_expand]
  congr 1
  exact Multiset.map_congr rfl fun α _ => hsingle α

/-- **All-rank unramified abelian projection formula (`AI_{L/F} ∘ BC_{L/F}`)**:
for any finite abelian Galois extension `e : F ≤ L`, any unramified base place `v : FinPlace F`,
and any rank-`n` Satake parameter `a : SatakeParameter n`, inducing the base-changed local family
`w ↦ a.baseChange (inc e) w` from `L` back to `F` equals the isobaric direct sum over
`χ : heckeBaseChangeKer e` of the twisted Satake parameters `a ⊗ χ_v` (the unramified local
Satake counterpart of Arthur–Clozel (1989), Ch. III, §6). -/
theorem SatakeParameter.induce_baseChange_eq_finsetDirectSum_twists
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (a : SatakeParameter n) :
    letI := incAlg e
    SatakeParameter.induce e v hdeg (fun w _ => a.baseChange (inc e) w) =
      (SatakeParameter.finsetDirectSum (Finset.univ : Finset (heckeBaseChangeKer e)) fun χ =>
        a.twistHecke χ.1 v (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).cast
        (by rw [Finset.card_univ, card_fintype_heckeBaseChangeKer_of_abelian e]) := by
  let := incAlg e
  rw [← SatakeParameter.eulerPolynomial_inj, SatakeParameter.eulerPolynomial_cast,
    SatakeParameter.eulerPolynomial_induce, SatakeParameter.eulerPolynomial_finsetDirectSum,
    Finset.prod_attach (Artin.above e v)
      (fun w => ((a.baseChange (inc e) w).eulerPolynomial).comp (X ^ w.relF (inc e))),
    SatakeParameter.eulerPolynomial_baseChange_comp_prod_above_eq_prod_twists e v hdeg a]

/-- Local `L`-factor corollary of `induce_baseChange_eq_finsetDirectSum_twists`:
`∏_{w ∣ v} L_w(s, BC_w(a))⁻¹ = ∏_{χ ∈ heckeBaseChangeKer e} L_v(s, a ⊗ χ_v)⁻¹`. -/
theorem SatakeParameter.eulerDen_baseChange_prod_above_eq_prod_twists
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {n : ℕ} (a : SatakeParameter n) (s : ℂ) :
    (∏ w ∈ Artin.above e v, (a.baseChange (inc e) w).eulerDen w s) =
      ∏ χ : heckeBaseChangeKer e,
        (a.twistHecke χ.1 v (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).eulerDen v s := by
  let := incAlg e
  have h := congrArg (fun c => SatakeParameter.eulerDen c v s)
    (SatakeParameter.induce_baseChange_eq_finsetDirectSum_twists e v hdeg a)
  rw [SatakeParameter.eulerDen_induce,
    Finset.prod_attach (Artin.above e v) (fun w => (a.baseChange (inc e) w).eulerDen w s),
    SatakeParameter.eulerDen_cast, SatakeParameter.eulerDen_finsetDirectSum] at h
  exact h

/-- Rankin–Selberg convolution corollary of `eulerDen_baseChange_prod_above_eq_prod_twists`
(applied to `a.tensor b.conj`, matching `RankinSelberg.eigenProducts`). -/
theorem SatakeParameter.rankinSelberg_eulerDen_baseChange_prod_above_eq_prod_twists
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L)
    {m n : ℕ} (a : SatakeParameter m) (b : SatakeParameter n) (s : ℂ) :
    (∏ w ∈ Artin.above e v,
        ((a.baseChange (inc e) w).tensor (b.baseChange (inc e) w).conj).eulerDen w s) =
      ∏ χ : heckeBaseChangeKer e,
        ((a.twistHecke χ.1 v
          (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).tensor b.conj).eulerDen v s := by
  have h := SatakeParameter.eulerDen_baseChange_prod_above_eq_prod_twists
    e v hdeg (a.tensor b.conj) s
  have hl :
      (∏ w ∈ Artin.above e v, ((a.tensor b.conj).baseChange (inc e) w).eulerDen w s) =
        ∏ w ∈ Artin.above e v,
          ((a.baseChange (inc e) w).tensor (b.baseChange (inc e) w).conj).eulerDen w s := by
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [SatakeParameter.baseChange_tensor, SatakeParameter.baseChange_conj]
  have hr :
      (∏ χ : heckeBaseChangeKer e,
          ((a.tensor b.conj).twistHecke χ.1 v
            (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).eulerDen v s) =
        ∏ χ : heckeBaseChangeKer e,
          ((a.twistHecke χ.1 v
            (unramified_of_mem_heckeBaseChangeKer e v hdeg χ)).tensor b.conj).eulerDen v s := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    rw [SatakeParameter.twistHecke_tensor_left]
  exact hl.symm.trans (h.trans hr)

end AbelianProjection

end TruthMines.Core.NumberTheory.Automorphic
