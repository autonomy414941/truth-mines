/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Compact Tuple Parseval, All-Rank Cuspidal Whittaker Injectivity, and Mirabolic-to-Whittaker Unfolding

1. **Compact Tuple Parseval & Plancherel on `(𝔸_K / K)^r`**: derives `L²` Parseval
   (`tuple_parseval_norm_sq`), sesquilinear Plancherel (`tuple_plancherel_inner`),
   Fourier uniqueness without summability (`tuple_eq_zero_of_fourierCoeff_eq_zero`), and
   `GL_r(K)`-unimodularity (`measurePreserving_tupleMulVecEquiv`) on `(Fin r → 𝔸_K)`
   modulo `K^r` directly from `Thesis.span_dense` and finite Bessel/Pythagoras inequalities.
2. **Column Filtration of `N_{m+1}` & All-Rank Unconditional Cuspidal Whittaker Injectivity**:
   constructs the column filtration `afterColumnsPattern (m + 1) r` and abelian column subgroups
   `singleColumnPattern (m + 1) r`, proves zero-cross-term coordinate concatenation and maximal
   parabolic zero-mode vanishing, and establishes unconditional Whittaker injectivity
   `cuspidal_eq_zero_iff_globalWhittakerCoeff_eq_zero` for continuous cuspidal automorphic
   functions in every rank `n ≥ 1`.
3. **All-Rank Cuspidal Mirabolic-to-Whittaker Unfolding**: constructs a general Borel cutoff of
   fiber integral `1` for any closed unimodular subgroup of a second-countable locally compact
   group (requiring no compact-open subgroup), and unfolds `mirabolicUnfoldedInner` and
   `globalRankinSelberg` (for `1 < s.re`) along the stage subgroups `Γ_m = P_{m+1}(K) ≥ ⋯ ≥ Γ_0 = N_{m+1}(K)`
   onto `N_{m+1}(K) \ G¹`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise

namespace TruthMines.Core.NumberTheory.Automorphic

section CompactTupleParseval

variable {K : Type*} [Field K] [NumberField K]

/-- Coordinatewise `K`-rational additive lattice `(Fin r → K)` inside `Fin r → Adele K`. -/
def tuplePrincipal (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    AddSubgroup (Fin r → Adele K) where
  carrier := {x | ∀ i : Fin r, x i ∈ Adele.principal K}
  zero_mem' _ := (Adele.principal K).zero_mem
  add_mem' hx hy i := (Adele.principal K).add_mem (hx i) (hy i)
  neg_mem' hx i := (Adele.principal K).neg_mem (hx i)

/-- Canonical additive equivalence `(Fin r → K) ≃+ tuplePrincipal r K`. -/
def tuplePrincipalEquiv (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    (Fin r → K) ≃+ tuplePrincipal r K where
  toFun a := ⟨fun i => algebraMap K (Adele K) (a i), fun i => ⟨a i, rfl⟩⟩
  invFun h i := (Adele.principalEquiv K).symm ⟨h.1 i, h.2 i⟩
  left_inv a := by
    funext i
    exact (Adele.principalEquiv K).symm_apply_apply (a i)
  right_inv h := by
    apply Subtype.ext
    funext i
    have heq := (Adele.principalEquiv K).apply_symm_apply ⟨h.1 i, h.2 i⟩
    exact congrArg Subtype.val heq
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact map_add (algebraMap K (Adele K)) (a i) (b i)

instance discreteTopology_tuplePrincipal (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (tuplePrincipal r K) := by
  let φ : tuplePrincipal r K → (Fin r → Adele.principal K) :=
    fun h i => ⟨h.1 i, h.2 i⟩
  have hcont : Continuous φ :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective φ := by
    intro h₁ h₂ heq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun heq i)
  apply discreteTopology_of_isOpen_singleton_zero
  have he : φ ⁻¹' {φ 0} = ({0} : Set (tuplePrincipal r K)) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hh => hinj hh, fun hh => hh ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {φ 0}).preimage hcont

instance countable_tuplePrincipal (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (tuplePrincipal r K) := by
  have : Countable K :=
    Function.Injective.countable (f := Adele.principalEquiv K) (Adele.principalEquiv K).injective
  exact (tuplePrincipalEquiv r K).symm.injective.countable

/-- The quotient `(Fin r → Adele K) ⧸ tuplePrincipal r K` is compact. -/
instance compactSpace_quotient_tuplePrincipal (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    CompactSpace ((Fin r → Adele K) ⧸ tuplePrincipal r K) := by
  obtain ⟨S, hS_comp, hS_cov⟩ := Adele.compact_reps K
  let C : Set (Fin r → Adele K) := Set.pi Set.univ fun _ : Fin r => S
  have hC_comp : IsCompact C := isCompact_univ_pi fun _ => hS_comp
  let π : (Fin r → Adele K) → ((Fin r → Adele K) ⧸ tuplePrincipal r K) := QuotientAddGroup.mk
  have hsurj : π '' C = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    choose a ha using fun i : Fin r => hS_cov (x i)
    refine ⟨fun i => x i - algebraMap K (Adele K) (a i), fun i _ => ha i, ?_⟩
    change QuotientAddGroup.mk (fun i => x i - algebraMap K (Adele K) (a i)) =
      QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    intro i
    change -(x i - algebraMap K (Adele K) (a i)) + x i ∈ Adele.principal K
    have hsub : -(x i - algebraMap K (Adele K) (a i)) + x i = algebraMap K (Adele K) (a i) := by
      abel
    rw [hsub]
    exact ⟨a i, rfl⟩
  refine ⟨?_⟩
  rw [← hsurj]
  exact hC_comp.image QuotientAddGroup.continuous_mk

/-- Product Haar measure `(Adele.dx K)^r` on `Fin r → Adele K`. -/
def tupleAdeleHaar (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    Measure (Fin r → Adele K) :=
  Measure.pi fun _ : Fin r => Adele.dx K

instance isAddHaarMeasure_tupleAdeleHaar (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    (tupleAdeleHaar r K).IsAddHaarMeasure := by
  unfold tupleAdeleHaar
  infer_instance

/-- Canonical exact measurable fundamental cube `s^r` for `tuplePrincipal r K` in `Fin r → Adele K`. -/
def tupleFundDomain (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (Fin r → Adele K) :=
  Set.pi Set.univ fun _ : Fin r => (exists_compact_exact_adele_domain K).choose

theorem measurableSet_tupleFundDomain (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (tupleFundDomain r K) :=
  MeasurableSet.univ_pi fun _ => (exists_compact_exact_adele_domain K).choose_spec.1

theorem tupleFundDomain_unique (r : ℕ) (K : Type*) [Field K] [NumberField K]
    (x : Fin r → Adele K) :
    ∃! h : tuplePrincipal r K, h +ᵥ x ∈ tupleFundDomain r K := by
  have hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  choose h hh_mem hh_uniq using fun i : Fin r => hu (x i)
  let h₀ : tuplePrincipal r K := ⟨fun i => (h i).1, fun i => (h i).2⟩
  refine ⟨h₀, fun i _ => hh_mem i, ?_⟩
  intro h₁ hh₁
  apply Subtype.ext
  funext i
  have hi : (⟨h₁.1 i, h₁.2 i⟩ : Adele.principal K) = h i :=
    hh_uniq i ⟨h₁.1 i, h₁.2 i⟩ (hh₁ i (Set.mem_univ i))
  exact congrArg Subtype.val hi

theorem isAddFundamentalDomain_tupleFundDomain (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsAddFundamentalDomain (tuplePrincipal r K) (tupleFundDomain r K) (tupleAdeleHaar r K) :=
  .mk' (measurableSet_tupleFundDomain r K).nullMeasurableSet (tupleFundDomain_unique r K)

theorem tupleAdeleHaar_tupleFundDomain_eq_one (r : ℕ) (K : Type*) [Field K] [NumberField K] :
    tupleAdeleHaar r K (tupleFundDomain r K) = 1 := by
  have hs_meas := (exists_compact_exact_adele_domain K).choose_spec.1
  have hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  have hs_dom : IsAddFundamentalDomain (Adele.principal K)
      (exists_compact_exact_adele_domain K).choose (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  unfold tupleAdeleHaar tupleFundDomain
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    adele_dx_domain_eq_one hs_dom, one_pow]

theorem tupleAdeleHaar_addFundamentalDomain_eq_one {r : ℕ}
    {D : Set (Fin r → Adele K)}
    (hD : IsAddFundamentalDomain (tuplePrincipal r K) D (tupleAdeleHaar r K)) :
    tupleAdeleHaar r K D = 1 := by
  rw [hD.measure_eq (isAddFundamentalDomain_tupleFundDomain r K)]
  exact tupleAdeleHaar_tupleFundDomain_eq_one r K

/-- Continuous additive automorphism `x ↦ δ *ᵥ x` on `Fin r → Adele K` induced by `δ ∈ GL_r(K)`. -/
def tupleMulVecEquiv {r : ℕ} (δ : Matrix.GeneralLinearGroup (Fin r) K) :
    (Fin r → Adele K) ≃ₜ+ (Fin r → Adele K) where
  toFun x := (algebraMap K (Adele K)).mapMatrix δ.val *ᵥ x
  invFun x := (algebraMap K (Adele K)).mapMatrix (δ⁻¹ : Matrix.GeneralLinearGroup (Fin r) K).val *ᵥ x
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← RingHom.map_mul (algebraMap K (Adele K)).mapMatrix,
      Units.inv_mul, map_one, Matrix.one_mulVec]
  right_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← RingHom.map_mul (algebraMap K (Adele K)).mapMatrix,
      Units.mul_inv, map_one, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add _ x y
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    change Continuous (fun x : Fin r → Adele K =>
      ∑ j : Fin r, algebraMap K (Adele K) (δ.val i j) * x j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    change Continuous (fun x : Fin r → Adele K =>
      ∑ j : Fin r,
        algebraMap K (Adele K) ((δ⁻¹ : Matrix.GeneralLinearGroup (Fin r) K).val i j) * x j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem tupleMulVecEquiv_mem_tuplePrincipal {r : ℕ}
    (δ : Matrix.GeneralLinearGroup (Fin r) K) {x : Fin r → Adele K}
    (hx : x ∈ tuplePrincipal r K) :
    tupleMulVecEquiv δ x ∈ tuplePrincipal r K := by
  intro i
  choose a ha using fun j : Fin r => hx j
  refine ⟨(δ.val *ᵥ a) i, ?_⟩
  change algebraMap K (Adele K) (∑ j : Fin r, δ.val i j * a j) =
    ∑ j : Fin r, algebraMap K (Adele K) (δ.val i j) * x j
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ha j]

theorem isAddFundamentalDomain_image_tupleMulVecEquiv {r : ℕ}
    (δ : Matrix.GeneralLinearGroup (Fin r) K) :
    IsAddFundamentalDomain (tuplePrincipal r K)
      ((tupleMulVecEquiv δ) '' tupleFundDomain r K) (tupleAdeleHaar r K) := by
  let L := tupleMulVecEquiv δ
  have hmeas' : MeasurableSet (L '' tupleFundDomain r K) :=
    L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_tupleFundDomain r K)
  let pEquiv : tuplePrincipal r K ≃ tuplePrincipal r K :=
    { toFun := fun h => ⟨tupleMulVecEquiv δ⁻¹ h.1, tupleMulVecEquiv_mem_tuplePrincipal δ⁻¹ h.2⟩
      invFun := fun h => ⟨L h.1, tupleMulVecEquiv_mem_tuplePrincipal δ h.2⟩
      left_inv := fun h => Subtype.ext (L.right_inv h.1)
      right_inv := fun h => Subtype.ext (L.left_inv h.1) }
  refine .mk' hmeas'.nullMeasurableSet fun x => ?_
  have hiff : ∀ h : tuplePrincipal r K,
      h +ᵥ x ∈ L '' tupleFundDomain r K ↔ pEquiv h +ᵥ L.symm x ∈ tupleFundDomain r K := by
    intro h
    change h.1 + x ∈ L '' tupleFundDomain r K ↔ L.symm h.1 + L.symm x ∈ tupleFundDomain r K
    have hadd : L.symm (h.1 + x) = L.symm h.1 + L.symm x := map_add L.symm h.1 x
    rw [← hadd]
    exact ⟨by rintro ⟨z, hz, hLz⟩; rw [← hLz, L.symm_apply_apply]; exact hz,
      fun hz => ⟨L.symm (h.1 + x), hz, L.apply_symm_apply _⟩⟩
  obtain ⟨h₀, hh₀, huniq⟩ := tupleFundDomain_unique r K (L.symm x)
  refine ⟨pEquiv.symm h₀, ?_, ?_⟩
  · dsimp only
    rw [hiff, pEquiv.apply_symm_apply]
    exact hh₀
  · intro h hh
    apply pEquiv.injective
    rw [pEquiv.apply_symm_apply]
    exact huniq (pEquiv h) ((hiff h).mp hh)

/-- Linear action `x ↦ δ *ᵥ x` of any `δ ∈ GL_r(K)` preserves `tupleAdeleHaar r K`
(by uniqueness of additive Haar measure and covolume-`1` lattice invariance). -/
theorem measurePreserving_tupleMulVecEquiv {r : ℕ}
    (δ : Matrix.GeneralLinearGroup (Fin r) K) :
    MeasurePreserving (tupleMulVecEquiv δ) (tupleAdeleHaar r K) (tupleAdeleHaar r K) := by
  let L := tupleMulVecEquiv δ
  let f : (Fin r → Adele K) → (Fin r → Adele K) := L
  have hf_cont : Continuous f := L.continuous
  have hleft : Function.LeftInverse L.symm f := L.left_inv
  have hright : Function.RightInverse L.symm f := L.right_inv
  let μ := tupleAdeleHaar r K
  let ν : Measure (Fin r → Adele K) := Measure.map f μ
  have hfin : IsFiniteMeasureOnCompacts ν :=
    ⟨fun C hC => by
      dsimp [ν]
      rw [Measure.map_apply hf_cont.measurable hC.isClosed.measurableSet]
      exact (L.toHomeomorph.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hopen : ν.IsOpenPosMeasure :=
    ⟨fun U hU hn => by
      dsimp [ν]
      rw [Measure.map_apply hf_cont.measurable hU.measurableSet]
      exact (hU.preimage hf_cont).measure_ne_zero μ (hn.preimage hright.surjective)⟩
  have hinv : ν.IsAddLeftInvariant :=
    ⟨fun z => by
      obtain ⟨w, rfl⟩ := hright.surjective z
      have hcomp : ((f w + ·) ∘ f) = (f ∘ (w + ·)) :=
        funext fun x => (map_add L w x).symm
      dsimp [ν]
      rw [Measure.map_map (measurable_const_add _) hf_cont.measurable, hcomp,
        ← Measure.map_map hf_cont.measurable (measurable_const_add _),
        map_add_left_eq_self]⟩
  have hhaar : ν.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hfin
      toIsOpenPosMeasure := hopen
      toIsAddLeftInvariant := hinv }
  have hsmul : ν = ν.addHaarScalarFactor μ • μ :=
    Measure.isAddLeftInvariant_eq_smul ν μ
  let D' : Set (Fin r → Adele K) := f '' tupleFundDomain r K
  have hD'_meas : MeasurableSet D' :=
    L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_tupleFundDomain r K)
  have hD'_dom : IsAddFundamentalDomain (tuplePrincipal r K) D' μ :=
    isAddFundamentalDomain_image_tupleMulVecEquiv δ
  have hν_D' : ν D' = 1 := by
    change Measure.map f μ D' = 1
    rw [Measure.map_apply hf_cont.measurable hD'_meas]
    have hpre : f ⁻¹' D' = tupleFundDomain r K := by
      ext x
      simp only [D', Set.mem_preimage, Set.mem_image]
      exact ⟨by rintro ⟨z, hz, hzx⟩; have hxz : z = x := hleft.injective hzx; rwa [← hxz],
        fun hx => ⟨x, hx, rfl⟩⟩
    rw [hpre, tupleAdeleHaar_tupleFundDomain_eq_one r K]
  have hc_one : ν.addHaarScalarFactor μ = 1 := by
    have heval := congrArg (fun m : Measure (Fin r → Adele K) => m D') hsmul
    rw [hν_D', Measure.smul_apply, tupleAdeleHaar_addFundamentalDomain_eq_one hD'_dom] at heval
    change (1 : ℝ≥0∞) = (ν.addHaarScalarFactor μ : ℝ≥0∞) * 1 at heval
    rw [mul_one] at heval
    exact ENNReal.coe_eq_one.mp heval.symm
  have hν_eq : ν = μ := by
    rw [hsmul, hc_one, one_smul]
  exact ⟨hf_cont.measurable, hν_eq⟩

/-- Standard `K^r`-indexed additive character `x ↦ ψ(∑_i a_i x_i)` on `Fin r → Adele K`. -/
def tuplePsi {r : ℕ} (a : Fin r → K) (x : Fin r → Adele K) : ℂ :=
  Adele.psi (∑ i : Fin r, algebraMap K (Adele K) (a i) * x i)

theorem continuous_tuplePsi {r : ℕ} (a : Fin r → K) :
    Continuous (tuplePsi a) :=
  Adele.continuous_psi.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))

theorem tuplePsi_eq_prod {r : ℕ} (a : Fin r → K) (x : Fin r → Adele K) :
    tuplePsi a x = ∏ i : Fin r, Adele.psi (algebraMap K (Adele K) (a i) * x i) := by
  unfold tuplePsi
  induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.sum_cons, AddChar.map_add_eq_mul, Finset.prod_cons, ih]

@[simp] theorem tuplePsi_zero_left {r : ℕ} (x : Fin r → Adele K) :
    tuplePsi (0 : Fin r → K) x = 1 := by
  simp [tuplePsi]

@[simp] theorem tuplePsi_zero_right {r : ℕ} (a : Fin r → K) :
    tuplePsi a (0 : Fin r → Adele K) = 1 := by
  simp [tuplePsi]

theorem tuplePsi_add_left {r : ℕ} (a b : Fin r → K) (x : Fin r → Adele K) :
    tuplePsi (a + b) x = tuplePsi a x * tuplePsi b x := by
  unfold tuplePsi
  have hsum : (∑ i : Fin r, algebraMap K (Adele K) ((a + b) i) * x i) =
      (∑ i : Fin r, algebraMap K (Adele K) (a i) * x i) +
        (∑ i : Fin r, algebraMap K (Adele K) (b i) * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, map_add, add_mul]
  rw [hsum, AddChar.map_add_eq_mul]

theorem tuplePsi_add_right {r : ℕ} (a : Fin r → K) (x y : Fin r → Adele K) :
    tuplePsi a (x + y) = tuplePsi a x * tuplePsi a y := by
  unfold tuplePsi
  have hsum : (∑ i : Fin r, algebraMap K (Adele K) (a i) * (x + y) i) =
      (∑ i : Fin r, algebraMap K (Adele K) (a i) * x i) +
        (∑ i : Fin r, algebraMap K (Adele K) (a i) * y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, mul_add]
  rw [hsum, AddChar.map_add_eq_mul]

@[simp] theorem norm_tuplePsi {r : ℕ} (a : Fin r → K) (x : Fin r → Adele K) :
    ‖tuplePsi a x‖ = 1 :=
  Adele.norm_psi _

theorem tuplePsi_neg_left {r : ℕ} (a : Fin r → K) (x : Fin r → Adele K) :
    tuplePsi (-a) x = starRingEnd ℂ (tuplePsi a x) := by
  have hmul : tuplePsi (-a) x * tuplePsi a x = 1 := by
    rw [← tuplePsi_add_left, neg_add_cancel, tuplePsi_zero_left]
  have hstar : starRingEnd ℂ (tuplePsi a x) * tuplePsi a x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_tuplePsi, one_pow,
      Complex.ofReal_one]
  have hne : tuplePsi a x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_tuplePsi]; exact one_ne_zero)
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

theorem tuplePsi_periodic {r : ℕ} (a : Fin r → K)
    (h : tuplePrincipal r K) (x : Fin r → Adele K) :
    tuplePsi a (h +ᵥ x) = tuplePsi a x := by
  change tuplePsi a (h.1 + x) = tuplePsi a x
  rw [tuplePsi_add_right]
  have hh : tuplePsi a h.1 = 1 := by
    rw [tuplePsi_eq_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨b, hb⟩ := h.2 i
    rw [← hb, ← map_mul]
    exact Adele.psi_diag _
  rw [hh, one_mul]

/-- Descent of `tuplePsi a` to a continuous character on `(Fin r → Adele K) ⧸ tuplePrincipal r K`. -/
def tupleCharQuot {r : ℕ} (a : Fin r → K) :
    C((Fin r → Adele K) ⧸ tuplePrincipal r K, ℂ) where
  toFun := Quotient.lift (tuplePsi a) fun x y hxy => by
    have hmem : -x + y ∈ tuplePrincipal r K := QuotientAddGroup.leftRel_apply.mp hxy
    have heq : y = (⟨-x + y, hmem⟩ : tuplePrincipal r K) +ᵥ x := by
      change y = (-x + y) + x
      abel
    rw [heq, tuplePsi_periodic]
  continuous_toFun :=
    (continuous_tuplePsi a).quotient_lift _

/-- Orthonormality of `tuplePsi` on `(tupleFundDomain r K, tupleAdeleHaar r K)`:
`∫_{x ∈ S_r} ψ(a · x) dx = 1` if `a = 0`, and `0` otherwise. -/
theorem integral_tuplePsi_eq_ite {r : ℕ} (a : Fin r → K) :
    (∫ x in tupleFundDomain r K, tuplePsi a x ∂tupleAdeleHaar r K) =
      if a = 0 then 1 else 0 := by
  let s := (exists_compact_exact_adele_domain K).choose
  have hs_meas : MeasurableSet s := (exists_compact_exact_adele_domain K).choose_spec.1
  have hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hres : (tupleAdeleHaar r K).restrict (tupleFundDomain r K) =
      Measure.pi (fun _ : Fin r => (Adele.dx K).restrict s) := by
    unfold tupleAdeleHaar tupleFundDomain
    exact Measure.restrict_pi_pi (fun _ : Fin r => Adele.dx K) (fun _ : Fin r => s)
  change (∫ x, tuplePsi a x ∂(tupleAdeleHaar r K).restrict (tupleFundDomain r K)) = _
  rw [hres]
  simp_rw [tuplePsi_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun i (t : Adele K) => Adele.psi (algebraMap K (Adele K) (a i) * t))]
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Pi.zero_apply, map_zero, zero_mul, AddChar.map_zero_eq_one]
    change (∫ _ in s, (1 : ℂ) ∂Adele.dx K) = 1
    rw [setIntegral_const, adele_dx_domain_real_eq_one hs_dom, one_smul]
  · rw [ite_eq_right ha]
    have hex : ∃ i : Fin r, a i ≠ 0 := by
      by_contra h
      exact ha (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (integral_psi_rational_mul_eq_zero hs_dom hi₀)

/-- Fourier coefficient `∫_{x ∈ S_r} f(x) conj(ψ(a · x)) dx` of `f : (Fin r → Adele K) → ℂ`. -/
def tupleFourierCoeff {r : ℕ} (f : (Fin r → Adele K) → ℂ) (a : Fin r → K) : ℂ :=
  ∫ x in tupleFundDomain r K, f x * starRingEnd ℂ (tuplePsi a x) ∂tupleAdeleHaar r K

theorem integrableOn_continuous_periodic_tupleFundDomain {r : ℕ}
    {f : (Fin r → Adele K) → ℂ} (hf_cont : Continuous f)
    (hf_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f (h +ᵥ x) = f x) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x : Fin r → Adele K, ‖f x‖ ≤ M) ∧
      IntegrableOn f (tupleFundDomain r K) (tupleAdeleHaar r K) := by
  let fq : C((Fin r → Adele K) ⧸ tuplePrincipal r K, ℂ) :=
    { toFun := Quotient.lift f fun x y hxy => by
        have hmem : -x + y ∈ tuplePrincipal r K := QuotientAddGroup.leftRel_apply.mp hxy
        have heq : y = (⟨-x + y, hmem⟩ : tuplePrincipal r K) +ᵥ x := by
          change y = (-x + y) + x
          abel
        rw [heq, hf_per]
      continuous_toFun := hf_cont.quotient_lift _ }
  let M : ℝ := ‖fq‖
  have hM_nn : 0 ≤ M := norm_nonneg fq
  have hbd : ∀ x : Fin r → Adele K, ‖f x‖ ≤ M := fun x =>
    ContinuousMap.norm_coe_le_norm fq (QuotientAddGroup.mk x)
  have hfin : tupleAdeleHaar r K (tupleFundDomain r K) < ⊤ := by
    rw [tupleAdeleHaar_tupleFundDomain_eq_one r K]
    exact ENNReal.one_lt_top
  have hint : IntegrableOn f (tupleFundDomain r K) (tupleAdeleHaar r K) :=
    (integrableOn_const (C := M) hfin.ne).mono' hf_cont.aestronglyMeasurable
      (.of_forall hbd)
  exact ⟨M, hM_nn, hbd, hint⟩

/-- Exact finite Pythagoras / Bessel identity on `(tupleFundDomain r K, tupleAdeleHaar r K)`:
for any continuous `tuplePrincipal`-periodic `f`, finite frequency set `A`, and coefficients `d`,
`∫_{S_r} ‖f(x) - ∑_{a ∈ A} d_a ψ(a · x)‖² dx =
 ∫_{S_r} ‖f(x)‖² dx - ∑_{a ∈ A} ‖c_a‖² + ∑_{a ∈ A} ‖d_a - c_a‖²`. -/
theorem tuple_bessel_pythagoras {r : ℕ}
    {f : (Fin r → Adele K) → ℂ} (hf_cont : Continuous f)
    (hf_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f (h +ᵥ x) = f x)
    (A : Finset (Fin r → K)) (d : (Fin r → K) → ℂ) :
    (∫ x in tupleFundDomain r K,
      ‖f x - ∑ a ∈ A, d a * tuplePsi a x‖ ^ 2 ∂tupleAdeleHaar r K) =
    (∫ x in tupleFundDomain r K, ‖f x‖ ^ 2 ∂tupleAdeleHaar r K) -
      (∑ a ∈ A, ‖tupleFourierCoeff f a‖ ^ 2) +
      (∑ a ∈ A, ‖d a - tupleFourierCoeff f a‖ ^ 2) := by
  let S := tupleFundDomain r K
  let μ := (tupleAdeleHaar r K).restrict S
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, tupleAdeleHaar_tupleFundDomain_eq_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨M, _, hbd, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf_cont hf_per
  have hbdd_int : ∀ {g : (Fin r → Adele K) → ℂ}, Continuous g →
      (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) → Integrable g μ := by
    rintro g hg_cont ⟨C, hC⟩
    exact (integrable_const C).mono' hg_cont.aestronglyMeasurable (.of_forall hC)
  have hf_int : Integrable f μ := hbdd_int hf_cont ⟨M, hbd⟩
  let P : (Fin r → Adele K) → ℂ := fun x => ∑ a ∈ A, d a * tuplePsi a x
  have hP_cont : Continuous P :=
    continuous_finsetSum A fun a _ => continuous_const.mul (continuous_tuplePsi a)
  have hP_bd : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C :=
    ⟨∑ a ∈ A, ‖d a‖, fun x =>
      (norm_sum_le A _).trans_eq (Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, norm_tuplePsi, mul_one])⟩
  obtain ⟨CP, hCP⟩ := hP_bd
  have hnorm_sq_eq : ∀ z w : ℂ,
      (((‖z - w‖ ^ 2 : ℝ) : ℂ)) =
        (((‖z‖ ^ 2 : ℝ) : ℂ)) - z * starRingEnd ℂ w - starRingEnd ℂ z * w +
          w * starRingEnd ℂ w := by
    intro z w
    have h1 : (((‖z - w‖ ^ 2 : ℝ) : ℂ)) = (z - w) * starRingEnd ℂ (z - w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (((‖z‖ ^ 2 : ℝ) : ℂ)) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, map_sub]
    ring
  have hint_f2 : Integrable (fun x => (((‖f x‖ ^ 2 : ℝ) : ℂ))) μ :=
    hbdd_int (Complex.continuous_ofReal.comp (hf_cont.norm.pow 2))
      ⟨M ^ 2, fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2⟩
  have hint_fP : Integrable (fun x => f x * starRingEnd ℂ (P x)) μ :=
    hbdd_int (hf_cont.mul (Complex.continuous_conj.comp hP_cont))
      ⟨M * CP, fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hbd x) (hCP x) (norm_nonneg _) (norm_nonneg _ |>.trans (hbd x))⟩
  have hint_Pf : Integrable (fun x => starRingEnd ℂ (f x) * P x) μ :=
    hbdd_int ((Complex.continuous_conj.comp hf_cont).mul hP_cont)
      ⟨M * CP, fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hbd x) (hCP x) (norm_nonneg _) (norm_nonneg _ |>.trans (hbd x))⟩
  have hint_PP : Integrable (fun x => P x * starRingEnd ℂ (P x)) μ :=
    hbdd_int (hP_cont.mul (Complex.continuous_conj.comp hP_cont))
      ⟨CP * CP, fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hCP x) (hCP x) (norm_nonneg _) (norm_nonneg _ |>.trans (hCP x))⟩
  have hIfP : (∫ x, f x * starRingEnd ℂ (P x) ∂μ) =
      ∑ a ∈ A, starRingEnd ℂ (d a) * tupleFourierCoeff f a := by
    have hpt : (fun x => f x * starRingEnd ℂ (P x)) =
        fun x => ∑ a ∈ A, starRingEnd ℂ (d a) * (f x * starRingEnd ℂ (tuplePsi a x)) := by
      funext x
      dsimp only [P]
      rw [_root_.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]
      ring
    rw [hpt, MeasureTheory.integral_finsetSum A
      (f := fun a x => starRingEnd ℂ (d a) * (f x * starRingEnd ℂ (tuplePsi a x)))
      fun a _ =>
        hbdd_int (continuous_const.mul (hf_cont.mul (Complex.continuous_conj.comp (continuous_tuplePsi a))))
          ⟨‖d a‖ * M, fun x => by
            rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_tuplePsi, mul_one]
            exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    rfl
  have hIPf : (∫ x, starRingEnd ℂ (f x) * P x ∂μ) =
      ∑ a ∈ A, d a * starRingEnd ℂ (tupleFourierCoeff f a) := by
    have hconj : (fun x => starRingEnd ℂ (f x) * P x) =
        fun x => starRingEnd ℂ (f x * starRingEnd ℂ (P x)) := by
      funext x
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hconj, integral_conj, hIfP, _root_.map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hIPP : (∫ x, P x * starRingEnd ℂ (P x) ∂μ) =
      ∑ a ∈ A, (((‖d a‖ ^ 2 : ℝ) : ℂ)) := by
    have hpt : (fun x => P x * starRingEnd ℂ (P x)) =
        fun x => ∑ a ∈ A, ∑ b ∈ A, (d a * starRingEnd ℂ (d b)) * tuplePsi (a - b) x := by
      funext x
      dsimp only [P]
      rw [_root_.map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, ← tuplePsi_neg_left b x, sub_eq_add_neg, tuplePsi_add_left]
      ring
    rw [hpt, MeasureTheory.integral_finsetSum A
      (f := fun a x => ∑ b ∈ A, (d a * starRingEnd ℂ (d b)) * tuplePsi (a - b) x)
      fun a _ =>
        hbdd_int (continuous_finsetSum A fun b _ =>
          continuous_const.mul (continuous_tuplePsi (a - b)))
          ⟨∑ b ∈ A, ‖d a * starRingEnd ℂ (d b)‖, fun x =>
            (norm_sum_le A _).trans_eq (Finset.sum_congr rfl fun b _ => by
              rw [norm_mul, norm_tuplePsi, mul_one])⟩]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [MeasureTheory.integral_finsetSum A
      (f := fun b x => (d a * starRingEnd ℂ (d b)) * tuplePsi (a - b) x)
      fun b _ =>
        hbdd_int (continuous_const.mul (continuous_tuplePsi (a - b)))
          ⟨‖d a * starRingEnd ℂ (d b)‖, fun x => by rw [norm_mul, norm_tuplePsi, mul_one]⟩]
    rw [Finset.sum_eq_single a]
    · rw [integral_const_mul]
      change (d a * starRingEnd ℂ (d a)) * (∫ x in S, tuplePsi (a - a) x ∂tupleAdeleHaar r K) = _
      rw [integral_tuplePsi_eq_ite, sub_self, ite_eq_left rfl, mul_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro b _ hba
      rw [integral_const_mul]
      change (d a * starRingEnd ℂ (d b)) * (∫ x in S, tuplePsi (a - b) x ∂tupleAdeleHaar r K) = 0
      rw [integral_tuplePsi_eq_ite, ite_eq_right (sub_ne_zero.mpr (Ne.symm hba)), mul_zero]
    · intro ha_not
      exact (ha_not ha).elim
  have hcomplex_eq :
      (∫ x, (((‖f x - P x‖ ^ 2 : ℝ) : ℂ)) ∂μ) =
        (((∫ x, ‖f x‖ ^ 2 ∂μ) - (∑ a ∈ A, ‖tupleFourierCoeff f a‖ ^ 2) +
          (∑ a ∈ A, ‖d a - tupleFourierCoeff f a‖ ^ 2) : ℝ) : ℂ) := by
    simp_rw [hnorm_sq_eq]
    have hsplit :
        (∫ x, (((‖f x‖ ^ 2 : ℝ) : ℂ)) - f x * starRingEnd ℂ (P x) -
            starRingEnd ℂ (f x) * P x + P x * starRingEnd ℂ (P x) ∂μ) =
          (∫ x, (((‖f x‖ ^ 2 : ℝ) : ℂ)) ∂μ) - (∫ x, f x * starRingEnd ℂ (P x) ∂μ) -
            (∫ x, starRingEnd ℂ (f x) * P x ∂μ) + (∫ x, P x * starRingEnd ℂ (P x) ∂μ) := by
      have h1 := integral_add ((hint_f2.sub hint_fP).sub hint_Pf) hint_PP
      have h2 := integral_sub (hint_f2.sub hint_fP) hint_Pf
      have h3 := integral_sub hint_f2 hint_fP
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3]
    have hofR_f : (∫ x, (((‖f x‖ ^ 2 : ℝ) : ℂ)) ∂μ) = (((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ)) :=
      integral_ofReal
    rw [hsplit, hofR_f, hIfP, hIPf, hIPP,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
    suffices hsum_alg :
        -(∑ a ∈ A, starRingEnd ℂ (d a) * tupleFourierCoeff f a) -
          (∑ a ∈ A, d a * starRingEnd ℂ (tupleFourierCoeff f a)) +
          (∑ a ∈ A, (((‖d a‖ ^ 2 : ℝ) : ℂ))) =
        -(∑ a ∈ A, (((‖tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ))) +
          (∑ a ∈ A, (((‖d a - tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ))) by
      linear_combination hsum_alg
    have hterm : ∀ a : Fin r → K,
        -(starRingEnd ℂ (d a) * tupleFourierCoeff f a) -
          (d a * starRingEnd ℂ (tupleFourierCoeff f a)) +
          (((‖d a‖ ^ 2 : ℝ) : ℂ)) =
        -(((‖tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ)) +
          (((‖d a - tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ)) := by
      intro a
      have hd : (((‖d a‖ ^ 2 : ℝ) : ℂ)) = d a * starRingEnd ℂ (d a) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc : (((‖tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ)) =
          tupleFourierCoeff f a * starRingEnd ℂ (tupleFourierCoeff f a) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdc : (((‖d a - tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ)) =
          (d a - tupleFourierCoeff f a) * starRingEnd ℂ (d a - tupleFourierCoeff f a) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hd, hc, hdc, map_sub]
      ring
    calc -(∑ a ∈ A, starRingEnd ℂ (d a) * tupleFourierCoeff f a) -
            (∑ a ∈ A, d a * starRingEnd ℂ (tupleFourierCoeff f a)) +
            (∑ a ∈ A, (((‖d a‖ ^ 2 : ℝ) : ℂ)))
        = ∑ a ∈ A, (-(starRingEnd ℂ (d a) * tupleFourierCoeff f a) -
            (d a * starRingEnd ℂ (tupleFourierCoeff f a)) +
            (((‖d a‖ ^ 2 : ℝ) : ℂ))) := by
          simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
      _ = ∑ a ∈ A, (-(((‖tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ)) +
            (((‖d a - tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ))) :=
          Finset.sum_congr rfl fun a _ => hterm a
      _ = -(∑ a ∈ A, (((‖tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ))) +
            (∑ a ∈ A, (((‖d a - tupleFourierCoeff f a‖ ^ 2 : ℝ) : ℂ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hofR_err : (∫ x, (((‖f x - P x‖ ^ 2 : ℝ) : ℂ)) ∂μ) =
      (((∫ x, ‖f x - P x‖ ^ 2 ∂μ : ℝ) : ℂ)) := integral_ofReal
  rw [hofR_err] at hcomplex_eq
  exact Complex.ofReal_injective hcomplex_eq

/-- **Compact Tuple Parseval Identity** on `(𝔸_K / K)^r` (requiring no Fourier-series summability):
for every continuous `tuplePrincipal`-periodic function `f : (Fin r → Adele K) → ℂ`,
`HasSum (fun a : Fin r → K => ‖tupleFourierCoeff f a‖ ^ 2) (∫_{S_r} ‖f(x)‖² dx)`. -/
theorem tuple_parseval_norm_sq {r : ℕ}
    {f : (Fin r → Adele K) → ℂ} (hf_cont : Continuous f)
    (hf_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f (h +ᵥ x) = f x) :
    HasSum (fun a : Fin r → K => ‖tupleFourierCoeff f a‖ ^ 2)
      (∫ x in tupleFundDomain r K, ‖f x‖ ^ 2 ∂tupleAdeleHaar r K) := by
  let I_f : ℝ := ∫ x in tupleFundDomain r K, ‖f x‖ ^ 2 ∂tupleAdeleHaar r K
  have hbessel : ∀ A : Finset (Fin r → K),
      (∑ a ∈ A, ‖tupleFourierCoeff f a‖ ^ 2) ≤ I_f := by
    intro A
    have hpy := tuple_bessel_pythagoras hf_cont hf_per A (tupleFourierCoeff f)
    have hnn : 0 ≤ ∫ x in tupleFundDomain r K,
        ‖f x - ∑ a ∈ A, tupleFourierCoeff f a * tuplePsi a x‖ ^ 2 ∂tupleAdeleHaar r K :=
      integral_nonneg fun _ => sq_nonneg _
    have hzero : (∑ a ∈ A, ‖tupleFourierCoeff f a - tupleFourierCoeff f a‖ ^ 2) = 0 := by
      simp
    rw [hpy, hzero, add_zero] at hnn
    linarith
  have hdense : Dense (Submodule.span ℂ (Set.range (tupleCharQuot (K := K) (r := r))) :
      Set C((Fin r → Adele K) ⧸ tuplePrincipal r K, ℂ)) := by
    refine Thesis.span_dense tupleCharQuot ?_ ?_ ?_ ?_
    · ext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact tuplePsi_zero_left x
    · intro a b
      ext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact tuplePsi_add_left a b x
    · intro a q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact norm_tuplePsi a x
    · intro q₁ q₂ hsep
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      rw [QuotientAddGroup.eq]
      intro i
      change (-x + y) i ∈ Adele.principal K
      refine Adele.psi_separates ((-x + y) i) fun c => ?_
      have heval := hsep (Pi.single i c)
      change tuplePsi (Pi.single i c) x = tuplePsi (Pi.single i c) y at heval
      have hsingle : ∀ z : Fin r → Adele K,
          tuplePsi (Pi.single i c) z = Adele.psi (algebraMap K (Adele K) c * z i) := by
        intro z
        unfold tuplePsi
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [hsingle x, hsingle y] at heval
      have hne : Adele.psi (algebraMap K (Adele K) c * x i) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [Adele.norm_psi]; exact one_ne_zero)
      have hratio : Adele.psi (-(algebraMap K (Adele K) c * x i)) *
          Adele.psi (algebraMap K (Adele K) c * y i) = 1 := by
        have h1 : Adele.psi (-(algebraMap K (Adele K) c * x i)) *
            Adele.psi (algebraMap K (Adele K) c * x i) = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        rwa [heval] at h1
      rw [← AddChar.map_add_eq_mul] at hratio
      have hlin : (-x + y) i * algebraMap K (Adele K) c =
          -(algebraMap K (Adele K) c * x i) + algebraMap K (Adele K) c * y i := by
        simp only [Pi.add_apply, Pi.neg_apply]
        ring
      rwa [hlin]
  let fq : C((Fin r → Adele K) ⧸ tuplePrincipal r K, ℂ) :=
    { toFun := Quotient.lift f fun x y hxy => by
        have hmem : -x + y ∈ tuplePrincipal r K := QuotientAddGroup.leftRel_apply.mp hxy
        have heq : y = (⟨-x + y, hmem⟩ : tuplePrincipal r K) +ᵥ x := by
          change y = (-x + y) + x
          abel
        rw [heq, hf_per]
      continuous_toFun := hf_cont.quotient_lift _ }
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P_q, hP_span, hP_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense fq) (Real.sqrt (ε / 2))
      (Real.sqrt_pos.mpr (half_pos hε))
  change P_q ∈ Submodule.span ℂ (Set.range tupleCharQuot) at hP_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨ coeff, hcoeff ⟩ := hP_span
  let A₀ : Finset (Fin r → K) := coeff.support
  have hP_eval : ∀ x : Fin r → Adele K,
      P_q (QuotientAddGroup.mk x) = ∑ a ∈ A₀, coeff a * tuplePsi a x := by
    intro x
    rw [← hcoeff]
    unfold Finsupp.sum
    change (∑ a ∈ A₀, (coeff a • tupleCharQuot a)) (QuotientAddGroup.mk x) = _
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    rfl
  have hsup_le : ∀ x : Fin r → Adele K,
      ‖f x - ∑ a ∈ A₀, coeff a * tuplePsi a x‖ ^ 2 ≤ ε / 2 := by
    intro x
    have hlt : ‖fq (QuotientAddGroup.mk x) - P_q (QuotientAddGroup.mk x)‖ ≤
        Real.sqrt (ε / 2) := by
      have h1 := ContinuousMap.norm_coe_le_norm (fq - P_q) (QuotientAddGroup.mk x)
      have h2 : ‖fq - P_q‖ < Real.sqrt (ε / 2) := by rwa [dist_eq_norm] at hP_dist
      exact h1.trans h2.le
    have hfx : fq (QuotientAddGroup.mk x) - P_q (QuotientAddGroup.mk x) =
        f x - ∑ a ∈ A₀, coeff a * tuplePsi a x := by
      rw [← hP_eval x]
      rfl
    rw [← hfx]
    calc ‖fq (QuotientAddGroup.mk x) - P_q (QuotientAddGroup.mk x)‖ ^ 2
        ≤ (Real.sqrt (ε / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlt 2
      _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hint_err :
      (∫ x in tupleFundDomain r K,
        ‖f x - ∑ a ∈ A₀, coeff a * tuplePsi a x‖ ^ 2 ∂tupleAdeleHaar r K) ≤ ε / 2 := by
    have hfin : tupleAdeleHaar r K (tupleFundDomain r K) < ⊤ := by
      rw [tupleAdeleHaar_tupleFundDomain_eq_one r K]
      exact ENNReal.one_lt_top
    have herr_cont : Continuous (fun x => ‖f x - ∑ a ∈ A₀, coeff a * tuplePsi a x‖ ^ 2) :=
      ((hf_cont.sub (continuous_finsetSum A₀ fun a _ =>
        continuous_const.mul (continuous_tuplePsi a))).norm).pow 2
    have herr_int : IntegrableOn
        (fun x => ‖f x - ∑ a ∈ A₀, coeff a * tuplePsi a x‖ ^ 2)
        (tupleFundDomain r K) (tupleAdeleHaar r K) :=
      (integrableOn_const (C := ε / 2) hfin.ne).mono' herr_cont.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hsup_le x)
    calc (∫ x in tupleFundDomain r K,
            ‖f x - ∑ a ∈ A₀, coeff a * tuplePsi a x‖ ^ 2 ∂tupleAdeleHaar r K)
        ≤ ∫ _ in tupleFundDomain r K, (ε / 2) ∂tupleAdeleHaar r K :=
          setIntegral_mono herr_int (integrableOn_const hfin.ne) hsup_le
      _ = ((tupleAdeleHaar r K).real (tupleFundDomain r K)) * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = ε / 2 := by
          simp [Measure.real, tupleAdeleHaar_tupleFundDomain_eq_one r K]
  have hA₀_gap : I_f - (∑ a ∈ A₀, ‖tupleFourierCoeff f a‖ ^ 2) ≤ ε / 2 := by
    have hpy := tuple_bessel_pythagoras hf_cont hf_per A₀ coeff
    have hrem_nn : 0 ≤ ∑ a ∈ A₀, ‖coeff a - tupleFourierCoeff f a‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨A₀, fun A hA => ?_⟩
  have hmono : (∑ a ∈ A₀, ‖tupleFourierCoeff f a‖ ^ 2) ≤
      (∑ a ∈ A, ‖tupleFourierCoeff f a‖ ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have hle_If : (∑ a ∈ A, ‖tupleFourierCoeff f a‖ ^ 2) ≤ I_f := hbessel A
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_If)]
  linarith

/-- **Sesquilinear Tuple Plancherel Identity** on `(𝔸_K / K)^r`:
for any continuous `tuplePrincipal`-periodic `f₁, f₂ : (Fin r → Adele K) → ℂ`,
`∑_{a ∈ K^r} c_{f₁}(a) conj(c_{f₂}(a))` is absolutely summable and converges to
`∫_{S_r} f₁(x) conj(f₂(x)) dx`. -/
theorem tuple_plancherel_inner {r : ℕ}
    {f₁ f₂ : (Fin r → Adele K) → ℂ}
    (hf₁_cont : Continuous f₁)
    (hf₁_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f₁ (h +ᵥ x) = f₁ x)
    (hf₂_cont : Continuous f₂)
    (hf₂_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f₂ (h +ᵥ x) = f₂ x) :
    Summable (fun a : Fin r → K =>
      ‖tupleFourierCoeff f₁ a * starRingEnd ℂ (tupleFourierCoeff f₂ a)‖) ∧
    HasSum (fun a : Fin r → K =>
      tupleFourierCoeff f₁ a * starRingEnd ℂ (tupleFourierCoeff f₂ a))
      (∫ x in tupleFundDomain r K, f₁ x * starRingEnd ℂ (f₂ x) ∂tupleAdeleHaar r K) := by
  have hp₁ := tuple_parseval_norm_sq hf₁_cont hf₁_per
  have hp₂ := tuple_parseval_norm_sq hf₂_cont hf₂_per
  have habs_sum : Summable (fun a : Fin r → K =>
      ‖tupleFourierCoeff f₁ a * starRingEnd ℂ (tupleFourierCoeff f₂ a)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (((hp₁.summable.add hp₂.summable).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, RCLike.norm_conj]
    have hamgm : 2 * (‖tupleFourierCoeff f₁ a‖ * ‖tupleFourierCoeff f₂ a‖) ≤
        ‖tupleFourierCoeff f₁ a‖ ^ 2 + ‖tupleFourierCoeff f₂ a‖ ^ 2 := by
      nlinarith [sq_nonneg (‖tupleFourierCoeff f₁ a‖ - ‖tupleFourierCoeff f₂ a‖)]
    linarith
  have hcoeff_lin : ∀ (α β : ℂ) (a : Fin r → K),
      tupleFourierCoeff (fun x => α * f₁ x + β * f₂ x) a =
        α * tupleFourierCoeff f₁ a + β * tupleFourierCoeff f₂ a := by
    intro α β a
    obtain ⟨M₁, _, hbd₁, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf₁_cont hf₁_per
    obtain ⟨M₂, _, hbd₂, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf₂_cont hf₂_per
    let μ := (tupleAdeleHaar r K).restrict (tupleFundDomain r K)
    have hμ_fin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, tupleAdeleHaar_tupleFundDomain_eq_one]; exact ENNReal.one_lt_top⟩
    have hint₁ : Integrable (fun x => f₁ x * starRingEnd ℂ (tuplePsi a x)) μ :=
      (integrable_const M₁).mono'
        (hf₁_cont.mul (Complex.continuous_conj.comp (continuous_tuplePsi a))).aestronglyMeasurable
        (.of_forall fun x => by rw [norm_mul, RCLike.norm_conj, norm_tuplePsi, mul_one]; exact hbd₁ x)
    have hint₂ : Integrable (fun x => f₂ x * starRingEnd ℂ (tuplePsi a x)) μ :=
      (integrable_const M₂).mono'
        (hf₂_cont.mul (Complex.continuous_conj.comp (continuous_tuplePsi a))).aestronglyMeasurable
        (.of_forall fun x => by rw [norm_mul, RCLike.norm_conj, norm_tuplePsi, mul_one]; exact hbd₂ x)
    unfold tupleFourierCoeff
    change (∫ x, (α * f₁ x + β * f₂ x) * starRingEnd ℂ (tuplePsi a x) ∂μ) = _
    have hpt : (fun x => (α * f₁ x + β * f₂ x) * starRingEnd ℂ (tuplePsi a x)) =
        fun x => α * (f₁ x * starRingEnd ℂ (tuplePsi a x)) +
          β * (f₂ x * starRingEnd ℂ (tuplePsi a x)) := by
      funext x; ring
    rw [hpt, integral_add (hint₁.const_mul α) (hint₂.const_mul β),
      integral_const_mul, integral_const_mul]
  have hp_polar : ∀ (α β : ℂ),
      HasSum (fun a : Fin r → K =>
        (((‖α * tupleFourierCoeff f₁ a + β * tupleFourierCoeff f₂ a‖ ^ 2 : ℝ) : ℂ)))
        (((∫ x in tupleFundDomain r K, ‖α * f₁ x + β * f₂ x‖ ^ 2 ∂tupleAdeleHaar r K : ℝ) : ℂ)) := by
    intro α β
    have hg_cont : Continuous (fun x => α * f₁ x + β * f₂ x) :=
      (continuous_const.mul hf₁_cont).add (continuous_const.mul hf₂_cont)
    have hg_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K),
        α * f₁ (h +ᵥ x) + β * f₂ (h +ᵥ x) = α * f₁ x + β * f₂ x := by
      intro h x; rw [hf₁_per h x, hf₂_per h x]
    have hpg := (Complex.hasSum_ofReal.mpr (tuple_parseval_norm_sq hg_cont hg_per))
    simpa only [hcoeff_lin α β] using hpg
  have hpol_alg : ∀ z w : ℂ,
      z * starRingEnd ℂ w =
        (1 / 4 : ℂ) * (
          (((‖(1 : ℂ) * z + (1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ)) -
          (((‖(1 : ℂ) * z + (-1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ)) +
          Complex.I * (((‖(1 : ℂ) * z + Complex.I * w‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * (((‖(1 : ℂ) * z + (-Complex.I) * w‖ ^ 2 : ℝ) : ℂ))) := by
    intro z w
    have hsq : ∀ u : ℂ, (((‖u‖ ^ 2 : ℝ) : ℂ)) = u * starRingEnd ℂ u := fun u => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hsq, map_add, map_mul, map_one, map_neg, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcomb :=
    ((((hp_polar 1 1).sub (hp_polar 1 (-1))).add
      ((hp_polar 1 Complex.I).mul_left Complex.I)).sub
      ((hp_polar 1 (-Complex.I)).mul_left Complex.I)).mul_left (1 / 4 : ℂ)
  refine ⟨habs_sum, ?_⟩
  have hterm_eq :
      (fun a : Fin r → K =>
        (1 / 4 : ℂ) * (
          (((‖(1 : ℂ) * tupleFourierCoeff f₁ a + (1 : ℂ) * tupleFourierCoeff f₂ a‖ ^ 2 : ℝ) : ℂ)) -
          (((‖(1 : ℂ) * tupleFourierCoeff f₁ a + (-1 : ℂ) * tupleFourierCoeff f₂ a‖ ^ 2 : ℝ) : ℂ)) +
          Complex.I * (((‖(1 : ℂ) * tupleFourierCoeff f₁ a +
            Complex.I * tupleFourierCoeff f₂ a‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * (((‖(1 : ℂ) * tupleFourierCoeff f₁ a +
            (-Complex.I) * tupleFourierCoeff f₂ a‖ ^ 2 : ℝ) : ℂ)))) =
      fun a => tupleFourierCoeff f₁ a * starRingEnd ℂ (tupleFourierCoeff f₂ a) :=
    funext fun a => (hpol_alg _ _).symm
  rw [hterm_eq] at hcomb
  convert hcomb using 1
  let μ := (tupleAdeleHaar r K).restrict (tupleFundDomain r K)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, tupleAdeleHaar_tupleFundDomain_eq_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨M₁, _, hbd₁, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf₁_cont hf₁_per
  obtain ⟨M₂, _, hbd₂, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf₂_cont hf₂_per
  have hint_sq : ∀ α β : ℂ, Integrable (fun x => (((‖α * f₁ x + β * f₂ x‖ ^ 2 : ℝ) : ℂ))) μ := by
    intro α β
    exact (integrable_const ((‖α‖ * M₁ + ‖β‖ * M₂) ^ 2)).mono'
      (Complex.continuous_ofReal.comp
        (((continuous_const.mul hf₁_cont).add (continuous_const.mul hf₂_cont)).norm.pow 2)).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖α * f₁ x + β * f₂ x‖ ≤ ‖α‖ * M₁ + ‖β‖ * M₂ :=
          (norm_add_le _ _).trans (add_le_add
            (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbd₁ x) (norm_nonneg _))
            (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbd₂ x) (norm_nonneg _)))
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  change (∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ) = _
  have hofR_sq : ∀ α β : ℂ,
      (((∫ x in tupleFundDomain r K, ‖α * f₁ x + β * f₂ x‖ ^ 2 ∂tupleAdeleHaar r K : ℝ) : ℂ)) =
        ∫ x, (((‖α * f₁ x + β * f₂ x‖ ^ 2 : ℝ) : ℂ)) ∂μ :=
    fun _ _ => integral_ofReal.symm
  rw [hofR_sq 1 1, hofR_sq 1 (-1), hofR_sq 1 Complex.I, hofR_sq 1 (-Complex.I),
    ← integral_const_mul Complex.I, ← integral_const_mul Complex.I]
  have hsub1 := integral_sub (hint_sq 1 1) (hint_sq 1 (-1))
  have hadd1 := integral_add ((hint_sq 1 1).sub (hint_sq 1 (-1)))
    ((hint_sq 1 Complex.I).const_mul Complex.I)
  have hsub2 := integral_sub
    (((hint_sq 1 1).sub (hint_sq 1 (-1))).add ((hint_sq 1 Complex.I).const_mul Complex.I))
    ((hint_sq 1 (-Complex.I)).const_mul Complex.I)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub1 hadd1 hsub2
  rw [← hsub1, ← hadd1, ← hsub2, ← integral_const_mul (1 / 4 : ℂ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact hpol_alg (f₁ x) (f₂ x)

/-- **Fourier Uniqueness on `(𝔸_K / K)^r` without Summability**:
if a continuous `tuplePrincipal`-periodic function `f : (Fin r → Adele K) → ℂ` has all
Fourier coefficients `tupleFourierCoeff f a = 0`, then `f = 0` everywhere. -/
theorem tuple_eq_zero_of_fourierCoeff_eq_zero {r : ℕ}
    {f : (Fin r → Adele K) → ℂ} (hf_cont : Continuous f)
    (hf_per : ∀ (h : tuplePrincipal r K) (x : Fin r → Adele K), f (h +ᵥ x) = f x)
    (hzero : ∀ a : Fin r → K, tupleFourierCoeff f a = 0) :
    f = 0 := by
  have hp := tuple_parseval_norm_sq hf_cont hf_per
  have hsum0 : (fun a : Fin r → K => ‖tupleFourierCoeff f a‖ ^ 2) = fun _ => 0 := by
    funext a; rw [hzero a, norm_zero, sq, mul_zero]
  rw [hsum0] at hp
  have hint0 : (∫ x in tupleFundDomain r K, ‖f x‖ ^ 2 ∂tupleAdeleHaar r K) = 0 :=
    hp.unique hasSum_zero
  funext x₀
  by_contra hne
  have hc_pos : 0 < ‖f x₀‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  let U : Set (Fin r → Adele K) := {x | ‖f x₀‖ / 2 < ‖f x‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont.norm
  have hx₀_U : x₀ ∈ U := half_lt_self (norm_pos_iff.mpr hne)
  let μ := tupleAdeleHaar r K
  let S := tupleFundDomain r K
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨x₀, hx₀_U⟩
  have hcov : U ⊆ ⋃ h : tuplePrincipal r K, U ∩ ((-h) +ᵥ S) := by
    intro x hx
    obtain ⟨h, hh, -⟩ := tupleFundDomain_unique r K x
    refine Set.mem_iUnion.mpr ⟨h, hx, ?_⟩
    exact ⟨h +ᵥ x, hh, by change -(h.1) + (h.1 + x) = x; abel⟩
  have hex_h : ∃ h : tuplePrincipal r K, 0 < μ (U ∩ ((-h) +ᵥ S)) := by
    by_contra hnone
    have hzero_piece : ∀ h : tuplePrincipal r K, μ (U ∩ ((-h) +ᵥ S)) = 0 := by
      intro h
      by_contra hne
      exact hnone ⟨h, pos_iff_ne_zero.mpr hne⟩
    have hle := (μ.mono hcov).trans (measure_iUnion_le (μ := μ) _)
    simp_rw [hzero_piece, _root_.tsum_zero] at hle
    exact hU_pos.not_ge hle
  obtain ⟨h₀, hh₀_pos⟩ := hex_h
  have hUS_meas : MeasurableSet (U ∩ S) :=
    hU_open.measurableSet.inter (measurableSet_tupleFundDomain r K)
  have hpre : (fun x : Fin r → Adele K => h₀.1 + x) ⁻¹' (U ∩ S) = U ∩ ((-h₀) +ᵥ S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxU, hxS⟩
      have hxU' : x ∈ U := by
        change ‖f x₀‖ / 2 < ‖f x‖
        have h1 : ‖f x₀‖ / 2 < ‖f (h₀ +ᵥ x)‖ := hxU
        rwa [hf_per h₀ x] at h1
      exact ⟨hxU', ⟨h₀.1 + x, hxS, by change -(h₀.1) + (h₀.1 + x) = x; abel⟩⟩
    · rintro ⟨hxU, ⟨y, hyS, hyx⟩⟩
      have hxU' : h₀.1 + x ∈ U := by
        change ‖f x₀‖ / 2 < ‖f (h₀ +ᵥ x)‖
        rw [hf_per h₀ x]
        exact hxU
      have hy_eq : h₀.1 + x = y := by
        have h1 : -(h₀.1) + y = x := hyx
        rw [← h1]
        abel
      exact ⟨hxU', hy_eq ▸ hyS⟩
  have hUS_pos : 0 < μ (U ∩ S) := by
    have hinv : μ ((fun x : Fin r → Adele K => h₀.1 + x) ⁻¹' (U ∩ S)) = μ (U ∩ S) :=
      measure_preimage_add μ h₀.1 (U ∩ S)
    rw [hpre] at hinv
    rwa [← hinv]
  have hUS_lt_top : μ (U ∩ S) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt
      (by rw [tupleAdeleHaar_tupleFundDomain_eq_one r K]; exact ENNReal.one_lt_top)
  obtain ⟨M, _, hbd, _⟩ := integrableOn_continuous_periodic_tupleFundDomain hf_cont hf_per
  have hS_lt_top : μ S < ⊤ := by
    rw [tupleAdeleHaar_tupleFundDomain_eq_one r K]; exact ENNReal.one_lt_top
  have hf2_int : IntegrableOn (fun x => ‖f x‖ ^ 2) S μ :=
    (integrableOn_const (C := M ^ 2) hS_lt_top.ne).mono'
      ((hf_cont.norm.pow 2).aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2)
  have hlow : (‖f x₀‖ / 2) ^ 2 * (μ (U ∩ S)).toReal ≤ ∫ x in S, ‖f x‖ ^ 2 ∂μ := by
    calc (‖f x₀‖ / 2) ^ 2 * (μ (U ∩ S)).toReal
        = ∫ _ in U ∩ S, (‖f x₀‖ / 2) ^ 2 ∂μ := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in U ∩ S, ‖f x‖ ^ 2 ∂μ :=
            setIntegral_mono_on (integrableOn_const hUS_lt_top.ne)
              (hf2_int.mono_set Set.inter_subset_right) hUS_meas
              fun x hx => pow_le_pow_left₀ hc_pos.le (le_of_lt hx.1) 2
      _ ≤ ∫ x in S, ‖f x‖ ^ 2 ∂μ :=
            setIntegral_mono_set hf2_int (.of_forall fun _ => sq_nonneg _)
              (Eventually.of_forall Set.inter_subset_right)
  have hstrict : 0 < (‖f x₀‖ / 2) ^ 2 * (μ (U ∩ S)).toReal :=
    mul_pos (pow_pos hc_pos 2) (ENNReal.toReal_pos hUS_pos.ne' hUS_lt_top.ne)
  linarith

end CompactTupleParseval

end TruthMines.Core.NumberTheory.Automorphic
