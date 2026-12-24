/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.GlobalPrimaryNorm

/-!
# The prime cyclic local-global matrix norm principle

Arthur–Clozel I §1, Lemma 1.2 (pp. 4–8, prime-degree case), for the actual
`GL_n` of arbitrary number fields, including all nonsemisimple matrices.
The source section permits general cyclic degrees; this theorem covers
the complete prime-degree specialization.
The componentwise adelic criterion gives one simultaneous rational norm
witness, and therefore also one simultaneous adelic witness. No claim
about composite degrees, spectral trace identities, or automorphic
induction existence is made here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module Algebra
open scoped TensorProduct
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open PrimaryNorm

variable {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E]
variable {n : ℕ}

/-- Each primary determinant norm gives the full primary-power norm,
and their product in the full commutant realizes the original matrix. -/
private theorem prime_exact_norm_of_primary_local {β : Type*} [Fintype β] [DecidableEq β]
    (p : β → F[X]) (k m : β → ℕ)
    (e : (Σ i : Σ b,Fin (m b),Fin (primaryDegrees p k m i)) ≃ Fin n)
    (hp : ∀ b, (p b).Monic ∧ Irreducible (p b)) (hk : ∀ b,0 < k b)
    (hm : ∀ b,0 < m b) (hinj : Function.Injective (fun b => (p b,k b)))
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) (hu : u.val = primaryBlockMatrix p k m e)
    (hlocal : ∀ w : Place E, ∃ a : AdelicGL n E,
      adelicGLEval n w (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
        adelicGLEval n w (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u))) :
    ∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u := by
  classical
  let q : β → E[X] := fun b => (p b).map (algebraMap F E)
  have hq (b : β) : (q b).Monic := (hp b).1.map _
  have hfix (b : β) : (q b).map (σ.toRingEquiv : E →+* E) = q b := by
    unfold q
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact σ.commutes x
  have hn (b : β) : q b ^ k b ≠ 1 := by
    intro hh
    have hdeg : (q b).natDegree = (p b).natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective _
    have hh' : 0 < (q b ^ k b).natDegree := by
      rw [(hq b).natDegree_pow,hdeg]
      exact Nat.mul_pos (hk b) (hp b).2.natDegree_pos
    rw [hh,Polynomial.natDegree_one] at hh'
    exact (Nat.lt_irrefl 0) hh'
  obtain ⟨e',he'⟩ := primaryBlockMatrix_map_exists p k m e (fun b => (hp b).1) (algebraMap F E)
  have hu' : u.val.map (algebraMap F E) = primaryBlockMatrix q k m e' := by rw [hu,he']
  apply (primary_exact_norm_iff q k m hq e' σ hfix hn u hu').mpr
  apply primaryNorm_of_blockNorms q k m σ hfix
  intro b
  let : Fact (Irreducible (p b)) := ⟨(hp b).2⟩
  let D := AdjoinRoot (p b)
  let : FiniteDimensional F D := (AdjoinRoot.powerBasis (hp b).2.ne_zero).finite
  let : NumberField D := NumberField.of_module_finite F D
  have hU := primaryRoot_isUnit p k m e (fun b => (hp b).1) u hu b (hm b)
  let u₀ : (AdjoinRoot (p b ^ k b))ˣ := hU.unit
  have hu₀ : u₀.val = AdjoinRoot.root (p b ^ k b) := hU.unit_spec
  let z : Dˣ := Units.map (reduce (p b) (k b) (hk b)).toMonoidHom u₀
  have hz : z.val = AdjoinRoot.root (p b) := by
    change reduce (p b) (k b) (hk b) u₀.val = _
    rw [hu₀]
    rfl
  have hz0 : (p b).eval₂ (algebraMap F D) z.val = 0 := by
    rw [hz]
    exact AdjoinRoot.eval₂_root _
  obtain ⟨y,hy⟩ := root_tensor_norm p k m e hp hk hinj σ hσ hd u hu hlocal b z hz0
  let : Nontrivial (AdjoinRoot (p b ^ k b)) :=
    (AdjoinRoot.nontrivial_iff_of_monic ((hp b).1.pow (k b))).mpr (by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, (hp b).1.natDegree_pow]
      exact Nat.mul_pos (hk b) (hp b).2.natDegree_pos)
  exact primaryPower_matrix_norm (p b) (k b) (m b) (hk b) u₀ hu₀ σ hσ hd
    (by rw [Polynomial.map_pow]; exact congrArg (fun x : E[X] => x^k b) (hfix b)) ⟨y,hy.trans (congrArg (fun x : D => x^m b) hz)⟩

private theorem norm_conj_fixed_period {G : Type*} [Group G] (α : MulAut G) (d : ℕ)
    (g a : G) (hg : α g = g) (hperiod : α^d = 1) :
    twistedNorm α d (g*a*g⁻¹) = g*twistedNorm α d a*g⁻¹ := by
  have hg' : α g⁻¹ = g⁻¹ := by rw [map_inv,hg]
  simpa only [inv_inv,hg',hperiod,MulAut.one_apply] using orderedNorm_twisted_conjugate α g⁻¹ a d

/-- Prime-degree cyclic local-global principle, with the true adelic
component norms on the right and an actual rational matrix norm on the
left. The proof handles all matrices and all places, without any
semisimplicity, ellipticity, or good-reduction hypothesis. -/
theorem prime_exact_norm_iff_adelic_components
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
      ∀ w : Place E, ∃ a : AdelicGL n E,
        adelicGLEval n w (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
          adelicGLEval n w (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u)) := by
  constructor
  · rintro ⟨a,ha⟩ w
    exact ⟨rationalGL n E a,by rw [adelicGalois_norm_rational,ha]⟩
  · intro hlocal
    classical
    obtain ⟨β,_,_,p,k,m,hp,hk,hm,hinj,e,⟨g,hg⟩⟩ := exists_primaryBlockMatrix u.val
    let u' := g*u*g⁻¹
    have hu' : u'.val = primaryBlockMatrix p k m e := by
      change g.val*u.val*g.inv = _
      rw [hg.eq,mul_assoc,g.val_inv,mul_one]
    let gE := GeneralLinearGroup.map (algebraMap F E) g
    let gA := rationalGL n E gE
    have hfixE : glCoefficients n σ gE = gE := by
      apply Units.ext
      ext i j
      exact σ.commutes (g i j)
    have hfixA : adelicGalois n σ gA = gA := by rw [adelicGalois_rationalGL,hfixE]
    have hperiodA : adelicGalois n σ ^ orderOf σ = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
    have hperiodE : glCoefficients n σ ^ orderOf σ = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
    have hlocal' (w : Place E) : ∃ a : AdelicGL n E,
        adelicGLEval n w (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
          adelicGLEval n w (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u')) := by
      obtain ⟨a,ha⟩ := hlocal w
      refine ⟨gA*a*gA⁻¹,?_⟩
      rw [norm_conj_fixed_period _ _ _ _ hfixA hperiodA]
      simp only [map_mul,map_inv,ha,u',gA,gE]
    obtain ⟨a,ha⟩ := prime_exact_norm_of_primary_local p k m e hp hk hm hinj σ hσ hd u' hu' hlocal'
    refine ⟨gE⁻¹*a*gE,?_⟩
    change twistedNorm (glCoefficients n σ) (orderOf σ) (gE⁻¹*a*gE) = _
    have hfixEinv : glCoefficients n σ gE⁻¹ = gE⁻¹ := by rw [map_inv,hfixE]
    have h := norm_conj_fixed_period (glCoefficients n σ) (orderOf σ) gE⁻¹ a hfixEinv hperiodE
    rw [inv_inv] at h
    rw [h,← show cyclicNorm σ n a = twistedNorm (glCoefficients n σ) (orderOf σ) a from rfl,ha]
    simp only [u',map_mul,map_inv,gE]
    group

/-- The ordinary completion formulation of the same local-global
principle. Each place uses the generator of its actual decomposition
group obtained by first return of the global generator. The positive
least-return conditions fix that return and its generator uniquely. This includes
split places, rather than discarding them or requiring an inert place. -/
theorem prime_exact_norm_iff_completion_norms
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
      ∀ w : Place E, ∃ (r : ℕ) (τ : MulAction.stabilizer Gal(E/F) w),
        0 < r ∧ τ.val = σ^r ∧
        (∀ j : ℕ, 0 < j → j < r → w.comap (σ^j).toRingHom ≠ w) ∧
        Subgroup.zpowers τ = ⊤ ∧ orderOf σ = r*orderOf τ ∧
        ∃ a : PlaceGL n w,
          twistedNorm (placeGalois τ.val n w (Place.stabilizer_comap τ)) (orderOf τ) a =
            GeneralLinearGroup.map (algebraMap E w.Completion) (GeneralLinearGroup.map (algebraMap F E) u) := by
  rw [prime_exact_norm_iff_adelic_components σ hσ hd u]
  constructor
  · intro h w
    obtain ⟨r,τ,hr,hτ,hno,hgen,hord⟩ := exists_firstReturn σ hσ w
    have hfix : w.comap (σ^r).toRingHom = w := by rw [← hτ]; exact Place.stabilizer_comap τ
    have hc := h w
    rw [hord,adelicGLEval_twistedNorm_range_iff σ n r (orderOf τ) w hr hfix hno] at hc
    exact ⟨r,τ,hr,hτ,hno,hgen,hord,by simpa only [← hτ,adelicGLEval_rationalGL] using hc⟩
  · intro h w
    obtain ⟨r,τ,hr,hτ,hno,hgen,hord,hc⟩ := h w
    have hfix : w.comap (σ^r).toRingHom = w := by rw [← hτ]; exact Place.stabilizer_comap τ
    rw [hord,adelicGLEval_twistedNorm_range_iff σ n r (orderOf τ) w hr hfix hno]
    simpa only [← hτ,adelicGLEval_rationalGL] using hc

/-- Existence of one actual adelic norm witness is equivalent to a
rational witness in prime cyclic degree. -/
theorem prime_exact_norm_iff_adelic_norm
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
      ∃ a : AdelicGL n E,
        twistedNorm (adelicGalois n σ) (orderOf σ) a = rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨rationalGL n E a,by rw [adelicGalois_norm_rational,ha]⟩
  · rintro ⟨a,ha⟩
    apply (prime_exact_norm_iff_adelic_components σ hσ hd u).mpr
    intro w
    exact ⟨a,congrArg (adelicGLEval n w) ha⟩

/-- The rational conjugacy-class norm image is exactly the simultaneous
adelic norm criterion on its representative, in prime cyclic degree. -/
theorem prime_rationalNormClasses_iff_adelic_norm
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) :
    ConjClasses.mk u ∈ Set.range (rationalNormClasses σ hσ n) ↔
      ∃ a : AdelicGL n E,
        twistedNorm (adelicGalois n σ) (orderOf σ) a = rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u) := by
  rw [rationalNormClasses_mem_range_iff_exactRepresentative,← prime_exact_norm_iff_adelic_norm σ hσ hd u]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,ha⟩, fun ⟨a,ha⟩ => ⟨⟨a,mem_rationalNorm_centralizer ha⟩,ha⟩⟩
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
