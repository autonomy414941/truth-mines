-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalDecomposition
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fintype.Option

/-! # The all-rank global averaged monogenic ideal-zeta series -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function Filter
open scoped BigOperators Classical Polynomial Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Chinese remainder theorem at the actual residue rings of the prime localizations. -/
def residueCRT {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    (𝓞 K ⧸ m) ≃+*
      ∀ v : (idealExponents m).support,
        PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ idealExponents m v.1 := by
  let e := idealExponents m
  let p (v : e.support) := v.1.asIdeal ^ e v.1
  have hc : Pairwise (IsCoprime on p) := fun v w h =>
    HeightOneSpectrum.isCoprime_pow_of_ne v.1 w.1 (Subtype.coe_injective.ne h) _ _
  have hprod : m = ∏ v : e.support, p v := by
    rw [← idealFromExponents_exponents hm]
    exact (Finset.prod_coe_sort e.support (fun v => v.asIdeal ^ e v)).symm
  have hi : m = ⨅ v : e.support, p v := by
    rw [hprod, Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (hc.set_pairwise _)]
    simp
  exact (Ideal.quotEquivOfEq hi).trans ((Ideal.quotientInfRingEquivPiQuotient p hc).trans
    (RingEquiv.piCongrRight fun v =>
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.1.asIdeal (PrimeDVR v.1) (e v.1)).toRingEquiv))

theorem residueCRT_mk {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (x : 𝓞 K)
    (v : (idealExponents m).support) :
    residueCRT hm (Ideal.Quotient.mk m x) v =
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (PrimeDVR v.1) x) := by
  rfl

/-- Independent coefficient choices become independent local coefficient choices,
with no constraint on sections or residue characteristic. -/
def residueTupleEquiv {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (d : ℕ) :
    (Fin d → (𝓞 K ⧸ m)) ≃
      (∀ v : (idealExponents m).support, Fin d →
        (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ idealExponents m v.1)) where
  toFun := fun a v i => residueCRT hm (a i) v
  invFun := fun b i => (residueCRT hm).symm (fun v => b v i)
  left_inv a := by funext i; exact (residueCRT hm).symm_apply_apply (a i)
  right_inv b := by funext v i; exact congrFun ((residueCRT hm).apply_symm_apply (fun w => b w i)) v

/-- The global average in the formal statement, before analytic weighting. -/
def globalAverage (K : Type) [Field K] [NumberField K] (n : ℕ) (c : 𝓞 K)
    (rep : ∀ m : Ideal (𝓞 K), (𝓞 K ⧸ m) → 𝓞 K) (m : Ideal (𝓞 K)) : ℂ :=
  ((m.absNorm : ℂ) ^ (n - 1))⁻¹ *
    ∑' α : Fin (n - 1) → (𝓞 K ⧸ m),
      (globalReducedIdealCoeff K n (fun i => rep m (α i)) c m : ℂ)

def primeRep (v : FinPlace K) (k : ℕ)
    (x : PrimeDVR v ⧸ IsLocalRing.maximalIdeal (PrimeDVR v) ^ k) : PrimeDVR v :=
  Classical.choose (Ideal.Quotient.mk_surjective x)

omit [NumberField K] in
@[simp] theorem primeRep_mk (v : FinPlace K) (k : ℕ)
    (x : PrimeDVR v ⧸ IsLocalRing.maximalIdeal (PrimeDVR v) ^ k) :
    Ideal.Quotient.mk _ (primeRep v k x) = x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

def averagedPrimeCoeff (n : ℕ) (c : 𝓞 K) (v : FinPlace K) (k : ℕ) : ℂ :=
  averagedLocalReducedIdealCoeff (PrimeDVR v) n (algebraMap (𝓞 K) (PrimeDVR v) c) (primeRep v) k

set_option maxHeartbeats 800000 in
theorem globalAverage_eq_prod (n : ℕ) (c : 𝓞 K)
    (rep : ∀ m : Ideal (𝓞 K), (𝓞 K ⧸ m) → 𝓞 K)
    (hrep : ∀ m x, Ideal.Quotient.mk m (rep m x) = x)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    globalAverage K n c rep m =
      ∏ v ∈ (idealExponents m).support, averagedPrimeCoeff n c v (idealExponents m v) := by
  let e := idealExponents m
  let B := ∀ v : e.support, Fin (n - 1) →
    (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1)
  let E : (Fin (n - 1) → (𝓞 K ⧸ m)) ≃ B := residueTupleEquiv hm (n - 1)
  let A (v : e.support) (α : Fin (n - 1) →
      PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1) : ℂ :=
    localReducedIdealCoeff (PrimeDVR v.1) n (fun i => primeRep v.1 (e v.1) (α i))
      (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1)
  have hmod : ∀ (α : Fin (n - 1) → (𝓞 K ⧸ m)) (v : e.support),
      localReducedIdealCoeff (PrimeDVR v.1) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v.1) (rep m (α i)))
        (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1) =
      localReducedIdealCoeff (PrimeDVR v.1) n (fun i => primeRep v.1 (e v.1) (E α v i))
        (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1) := by
    intro α v
    apply localReducedIdealCoeff_congr_mod n (e v.1)
    · intro i
      rw [primeRep_mk, ← residueCRT_mk hm, hrep]
      rfl
    · rfl
  have hnorm : (m.absNorm : ℂ) ^ (n - 1) =
      ∏ v : e.support, (v.1.asIdeal.absNorm : ℂ) ^ ((n - 1) * e v.1) := by
    rw [← idealFromExponents_exponents hm, idealFromExponents_norm, Nat.cast_prod, ← Finset.prod_pow]
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  have : Finite (𝓞 K ⧸ m) := Ring.HasFiniteQuotients.finiteQuotient hm
  let := Fintype.ofFinite (𝓞 K ⧸ m)
  let (v : e.support) := Fintype.ofFinite
    (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1)
  unfold globalAverage
  simp_rw [globalReducedIdealCoeff_eq_prod n _ c hm, Int.cast_prod]
  have hsum : (∑' α : Fin (n - 1) → (𝓞 K ⧸ m),
      ∏ v ∈ e.support, (localReducedIdealCoeff (PrimeDVR v) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (rep m (α i)))
        (algebraMap (𝓞 K) (PrimeDVR v) c) (e v) : ℂ)) =
      ∏ v : e.support, ∑' α, A v α := by
    simp_rw [← Finset.prod_coe_sort e.support]
    trans ∑' α : Fin (n - 1) → (𝓞 K ⧸ m), ∏ v : e.support, A v (E α v)
    · exact tsum_congr fun α => Finset.prod_congr rfl fun v _ => congrArg Int.cast (hmod α v)
    calc
      _ = ∑' b : B, ∏ v, A v (b v) := E.tsum_eq (fun b : B => ∏ v, A v (b v))
      _ = _ := by
        rw [tsum_fintype]
        simp_rw [tsum_fintype]
        exact (Fintype.prod_sum A).symm
  rw [hsum, hnorm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ v : e.support, averagedPrimeCoeff n c v.1 (e v.1) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      unfold averagedPrimeCoeff averagedLocalReducedIdealCoeff
      rw [primeDVR_residueCard]
    _ = _ := Finset.prod_coe_sort e.support (fun v => averagedPrimeCoeff n c v (e v))

/-! ## Finite products of absolutely convergent local series -/

theorem hasSum_finitePi {R : Type*} [NormedField R] [CompleteSpace R]
    (ι : Type) [Fintype ι] (f : ι → ℕ → R)
    (h : ∀ i, Summable fun k => ‖f i k‖) :
    HasSum (fun a : ι → ℕ => ∏ i, f i (a i)) (∏ i, ∑' k, f i k) ∧
      Summable (fun a : ι → ℕ => ‖∏ i, f i (a i)‖) := by
  let box (N : ℕ) := Fintype.piFinset (fun _ : ι => Finset.range N)
  have hc : ∀ t : Finset (ι → ℕ), ∃ N : ℕ, ∀ M ≥ N, t ⊆ box M := by
    intro t
    let u := t.biUnion fun a => (Finset.univ : Finset ι).image a
    refine ⟨u.sup id + 1, fun M hM a ha => Fintype.mem_piFinset.mpr ?_⟩
    intro i
    have hi : a i ∈ u := Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    have hb : a i ≤ u.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (by omega)
  have hnorm : Summable (fun a : ι → ℕ => ‖∏ i, f i (a i)‖) := by
    refine summable_of_sum_le (fun a => norm_nonneg _) (c := ∏ i, ∑' k, ‖f i k‖) fun t => ?_
    obtain ⟨N, hN⟩ := hc t
    simp_rw [norm_prod]
    calc
      _ ≤ ∑ a ∈ box N, ∏ i, ‖f i (a i)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (hN N le_rfl) (fun a _ _ =>
          Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ i, ∑ k ∈ Finset.range N, ‖f i k‖ :=
        Finset.sum_prod_piFinset (Finset.range N) (fun (i : ι) (k : ℕ) => ‖f i k‖)
      _ ≤ _ := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (fun i _ => (h i).sum_le_tsum _ (fun _ _ => norm_nonneg _))
  refine ⟨?_, hnorm⟩
  have hb : Tendsto box atTop atTop := tendsto_atTop_atTop.mpr hc
  have hlim₁ := hnorm.of_norm.hasSum.comp hb
  have hlim₂ : Tendsto (fun N : ℕ => ∑ a ∈ box N, ∏ i, f i (a i)) atTop
      (𝓝 (∏ i, ∑' k, f i k)) := by
    simp_rw [box, Finset.sum_prod_piFinset]
    exact tendsto_finsetProd Finset.univ (fun i _ => (h i).of_norm.hasSum.tendsto_sum_nat)
  exact (tendsto_nhds_unique hlim₁ hlim₂) ▸ hnorm.of_norm.hasSum

/-- Extend a finite tuple by zero. -/
def supportTupleEquiv {ι : Type} (s : Finset ι) :
    (s → ℕ) ≃ {e : ι →₀ ℕ // e.support ⊆ s} where
  toFun b := ⟨(Finsupp.equivFunOnFinite.symm b).embDomain
    (Function.Embedding.subtype (fun v => v ∈ s)), by
      intro v hv
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hv)
        (Finsupp.embDomain_of_notMem_range _ _ v (by
          rintro ⟨w,rfl⟩
          exact hn w.2))⟩
  invFun e v := e.1 v
  left_inv b := by
    funext v
    exact Finsupp.embDomain_apply_self _ _ v
  right_inv e := by
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ s
    · exact Finsupp.embDomain_apply_self _ _ (⟨v,hv⟩ : s)
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨w,rfl⟩; exact hv w.2)]
      exact (Finsupp.notMem_support_iff.mp (fun h => hv (e.2 h))).symm

theorem hasSum_supported {R : Type*} {ι : Type} [NormedField R] [CompleteSpace R]
    (s : Finset ι) (f : ι → ℕ → R) (hf₀ : ∀ i, f i 0 = 1)
    (hf : ∀ i, Summable fun k => ‖f i k‖) :
    HasSum (fun e : {e : ι →₀ ℕ // e.support ⊆ s} => e.1.prod f)
      (∏ i ∈ s, ∑' k, f i k) ∧
    Summable (fun e : {e : ι →₀ ℕ // e.support ⊆ s} => ‖e.1.prod f‖) := by
  let E := supportTupleEquiv s
  have he (b : s → ℕ) : (E b).1.prod f = ∏ i : s, f i (b i) := by
    rw [Finsupp.prod_of_support_subset (E b).1 (E b).2 _ (fun v _ => hf₀ v),
      ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    exact congrFun (E.symm_apply_apply b) i
  obtain ⟨hh, hn⟩ := hasSum_finitePi s (fun i k => f i k) (fun i => hf i)
  rw [← Finset.prod_coe_sort s (fun i => ∑' k, f i k)]
  exact ⟨E.hasSum_iff.mp (hh.congr_fun he),
    E.summable_iff.mp (hn.congr fun b => congrArg norm (he b).symm)⟩

/-- Absolute summability of the positive-exponent masses is sufficient for the
full ideal-indexed Euler expansion, not just convergence of its Euler product. -/
theorem hasSum_finsupp_euler {R : Type*} {ι : Type} [NormedField R] [CompleteSpace R]
    (f : ι → ℕ → R) (hf₀ : ∀ i, f i 0 = 1)
    (hf : ∀ i, Summable fun k => ‖f i k‖)
    (htail : Summable fun i => ∑' k : ℕ, ‖f i (k + 1)‖)
    {L : R} (hprod : HasProd (fun i => ∑' k, f i k) L) :
    HasSum (fun e : ι →₀ ℕ => e.prod f) L := by
  let F (e : ι →₀ ℕ) := e.prod f
  let tail (i : ι) := ∑' k : ℕ, ‖f i (k + 1)‖
  have htailpos (i : ι) : 0 ≤ tail i := tsum_nonneg fun _ => norm_nonneg _
  have hnorm (e : ι →₀ ℕ) : ‖F e‖ = e.prod (fun i k => ‖f i k‖) := by
    unfold F Finsupp.prod
    exact norm_prod _ _
  have hsum : Summable (fun e : ι →₀ ℕ => ‖F e‖) := by
    refine summable_of_sum_le (fun e => norm_nonneg _) (c := Real.exp (∑' i, tail i)) fun t => ?_
    let s := t.biUnion Finsupp.support
    let g : t ↪ {e : ι →₀ ℕ // e.support ⊆ s} :=
      ⟨fun e => ⟨e.1, fun v hv => Finset.mem_biUnion.mpr ⟨e.1,e.2,hv⟩⟩,
        fun _ _ h => Subtype.ext (congrArg (fun z : {e : ι →₀ ℕ // e.support ⊆ s} => z.1) h)⟩
    have hnormsum := (hasSum_supported s (fun i k => ‖f i k‖)
      (fun i => by rw [hf₀, norm_one])
      (fun i => (hf i).congr fun k => (norm_norm _).symm)).1
    have hbound : (∑ e ∈ t, ‖F e‖) ≤ ∏ i ∈ s, ∑' k, ‖f i k‖ := by
      rw [← hnormsum.tsum_eq]
      rw [← Finset.sum_attach t]
      change (∑ e ∈ t.attach, ‖F e.1‖) ≤ _
      simp_rw [hnorm]
      exact (Finset.sum_map t.attach g
        (fun e => e.1.prod (fun i k => ‖f i k‖))).symm.le.trans
          (hnormsum.summable.sum_le_tsum (t.attach.map g) (fun e _ =>
            Finset.prod_nonneg fun _ _ => norm_nonneg _))
    refine hbound.trans ?_
    have hf1 (i : ι) : (∑' k, ‖f i k‖) = 1 + tail i := by
      rw [(hf i).tsum_eq_zero_add, hf₀, norm_one]
    simp_rw [hf1]
    calc
      _ ≤ ∏ i ∈ s, Real.exp (tail i) :=
        Finset.prod_le_prod₀ (fun i _ => by linarith [htailpos i])
          (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (tail i))
      _ = Real.exp (∑ i ∈ s, tail i) := by rw [Real.exp_sum]
      _ ≤ Real.exp (∑' i, tail i) := Real.exp_le_exp.mpr
        (htail.sum_le_tsum s (fun i _ => htailpos i))
  let G (s : Finset ι) (e : ι →₀ ℕ) := if e.support ⊆ s then F e else 0
  have hlim : Tendsto (fun s : Finset ι => ∑' e, G s e) atTop (𝓝 (∑' e, F e)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro e
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop e.support] with s hs
      simp [G, hs]
    · exact Eventually.of_forall fun s e => by unfold G; split_ifs <;> simp
  have heq (s : Finset ι) : (∑' e, G s e) = ∏ i ∈ s, ∑' k, f i k := by
    rw [← (hasSum_supported s f hf₀ hf).1.tsum_eq]
    calc
      _ = ∑' e, ({e : ι →₀ ℕ | e.support ⊆ s} : Set (ι →₀ ℕ)).indicator F e :=
        tsum_congr fun e => by by_cases h : e.support ⊆ s <;> simp [G, Set.indicator, h]
      _ = _ := (tsum_subtype _ F).symm
  simp_rw [heq] at hlim
  have hsame : (∑' e, F e) = L := tendsto_nhds_unique hlim hprod
  exact hsame ▸ hsum.of_norm.hasSum

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
