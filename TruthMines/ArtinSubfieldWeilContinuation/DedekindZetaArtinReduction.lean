import TruthMines.ArtinSubfieldWeilContinuation.PermutationDoubleCosetEulerFactor
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RepresentationTheory.Maschke
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Euler Product Bridge on `NumberField.dedekindZeta` and Unconditional `ArtinConjecture → DedekindConjecture`

This module completes the unconditional pure-kernel machine verification of the classical
Artin-to-Dedekind reduction directly on Levent Alpöge's exact 7 December 2026 Lean definitions
(`ArtinHolomorphy.lean` and `DedekindConjecture.lean`) and Mathlib's `NumberField.dedekindZeta`:

1. **General `Finsupp` Euler-product convergence theorem** (`hasProd_finsupp_eulerProduct`):
   for any index type `α` and `f : α → ℂ` satisfying `‖f v‖ < 1` and
   `Summable (fun c : α →₀ ℕ => ‖c.prod (fun v e => f v ^ e)‖)`, the infinite product of
   `(1 - f v)⁻¹` converges unconditionally (`HasProd`) to `∑' c : α →₀ ℕ, c.prod (fun v e => f v ^ e)`.
2. **Dedekind-zeta Euler product over `HeightOneSpectrum` and tower fiber grouping**
   (`hasProd_dedekindZeta_eulerProduct`, `hasProd_dedekindZeta_tower_cosetPermRep`):
   for every number field `F` and every `s : ℂ` with `1 < s.re`,
   `HasProd (fun w : HeightOneSpectrum (𝓞 F) => (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta F s)`,
   and in any Galois-closed tower `K → M → L`, grouping primes `w ∣ v` above `HeightOneSpectrum (𝓞 K)`
   identifies `NumberField.dedekindZeta M s` with the Artin Euler product of `cosetPermRep G H`
   (including all ramified primes).
3. **Semisimple Maschke holomorphy for invariant-free representations**
   (`artinConjecture_entire_of_invariants_eq_bot`):
   under `ArtinConjecture`, every finite-dimensional representation `ρ : Representation ℂ (L ≃ₐ[K] L) V`
   (`V : Type`) satisfying `Representation.invariants ρ = ⊥` admits an entire function `f : ℂ → ℂ`
   representing its global Artin Euler product on `1 < s.re`.
4. **Unconditional `ArtinConjecture → DedekindQuotient ∧ DedekindCompositum`**
   (`artinConjecture_implies_dedekindQuotient`, `artinConjecture_implies_dedekindCompositum`,
   `artinConjecture_implies_dedekindConjecture`):
   - passing to the `Type 0` Galois closure `normalClosure k K (AlgebraicClosure k)` and splitting
     `ℂ[G ⧸ H] ≅ ℂ ⊕ V₀` (`V₀^G = ⊥`) proves `DedekindQuotient`;
   - embedding `0 → ℂ[G ⧸ (H_K ⊔ H_M)] → ℂ[G ⧸ H_K] ⊕ ℂ[G ⧸ H_M] → ℂ[G ⧸ (H_K ⊓ H_M)]` inside
     `normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)` and splitting via Maschke's theorem produces an
     invariant-free complement `W` (`W^G = ⊥`), proving `DedekindCompositum`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinSubfieldWeilContinuation

open NumberField IsDedekindDomain Filter Asymptotics IntermediateField
open scoped Topology BigOperators nonZeroDivisors

noncomputable section

section FinsuppEulerProduct

/-- Finite-support partial Euler product identity on `α →₀ ℕ`: for any finite set `S : Finset α` and
any `f : α → ℂ` with `‖f v‖ < 1`, the sum of `∏_{v ∈ c.support} f(v)^{c(v)}` over all `c : α →₀ ℕ`
supported in `S` equals `∏ v ∈ S, (1 - f v)⁻¹`. -/
lemma prod_inv_one_sub_eq_tsum_finsupp_supported {α : Type*} [DecidableEq α]
    (f : α → ℂ) (hnorm : ∀ v : α, ‖f v‖ < 1)
    (hsum : Summable (fun c : α →₀ ℕ => ‖c.prod (fun v e => f v ^ e)‖))
    (S : Finset α) :
    (∏ v ∈ S, (1 - f v)⁻¹) =
      ∑' c : {c : α →₀ ℕ // c.support ⊆ S},
        c.1.prod (fun v e => f v ^ e) := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    let zSub : {c : α →₀ ℕ // c.support ⊆ (∅ : Finset α)} := ⟨0, by simp⟩
    have huniq :
        ∀ c : {c : α →₀ ℕ // c.support ⊆ (∅ : Finset α)}, c = zSub := by
      intro c
      ext v
      by_contra hv
      have hmem : v ∈ c.1.support := Finsupp.mem_support_iff.mpr hv
      have hemp : v ∈ (∅ : Finset α) := c.2 hmem
      simp at hemp
    let _ : Fintype {c : α →₀ ℕ // c.support ⊆ (∅ : Finset α)} :=
      ⟨{zSub}, fun c => Finset.mem_singleton.mpr (huniq c)⟩
    have huniv :
        (Finset.univ : Finset {c : α →₀ ℕ // c.support ⊆ (∅ : Finset α)}) =
          {zSub} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun c _ => huniq c⟩
    rw [tsum_fintype, huniv, Finset.sum_singleton]
    change (1 : ℂ) = (0 : α →₀ ℕ).prod (fun v e => f v ^ e)
    simp
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hgeom_norm : Summable (fun k : ℕ => ‖f a ^ k‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hnorm a)
    have hsub_norm :
        Summable (fun c : {c : α →₀ ℕ // c.support ⊆ S'} =>
          ‖c.1.prod (fun v e => f v ^ e)‖) :=
      hsum.subtype _
    have hgeom_eq : (1 - f a)⁻¹ = ∑' k : ℕ, f a ^ k :=
      (tsum_geometric_of_norm_lt_one (hnorm a)).symm
    rw [hgeom_eq, tsum_mul_tsum_of_summable_norm hgeom_norm hsub_norm]
    let eIns :
        ℕ × {c : α →₀ ℕ // c.support ⊆ S'} ≃
          {c : α →₀ ℕ // c.support ⊆ insert a S'} :=
      { toFun := fun p =>
          ⟨Finsupp.single a p.1 + p.2.1, by
            intro v hv
            rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
            · have hva : v = a := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
              rw [hva]; exact Finset.mem_insert_self a S'
            · exact Finset.mem_insert_of_mem (p.2.2 h2)⟩
        invFun := fun c =>
          (c.1 a,
           ⟨c.1.erase a, by
             intro v hv
             rw [Finsupp.support_erase, Finset.mem_erase] at hv
             rcases Finset.mem_insert.mp (c.2 hv.2) with rfl | hS'
             · exact absurd rfl hv.1
             · exact hS'⟩)
        left_inv := fun p => by
          rcases p with ⟨k, ⟨c', hc'⟩⟩
          have hc'a : c' a = 0 := by
            by_contra hne
            exact ha (hc' (Finsupp.mem_support_iff.mpr hne))
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change (Finsupp.single a k + c') a = k
            rw [Finsupp.add_apply, Finsupp.single_eq_same, hc'a, add_zero]
          · ext v
            change (Finsupp.single a k + c').erase a v = c' v
            by_cases hva : v = a
            · rw [hva, Finsupp.erase_same, hc'a]
            · rw [Finsupp.erase_ne hva, Finsupp.add_apply, Finsupp.single_eq_of_ne hva, zero_add]
        right_inv := fun c => by
          apply Subtype.ext
          ext v
          change (Finsupp.single a (c.1 a) + c.1.erase a) v = c.1 v
          rw [Finsupp.add_apply]
          by_cases hva : v = a
          · rw [hva, Finsupp.single_eq_same, Finsupp.erase_same, add_zero]
          · rw [Finsupp.single_eq_of_ne hva, Finsupp.erase_ne hva, zero_add] }
    rw [← eIns.tsum_eq]
    refine tsum_congr fun p => ?_
    rcases p with ⟨k, ⟨c', hc'⟩⟩
    have hc'a : c' a = 0 := by
      by_contra hne
      exact ha (hc' (Finsupp.mem_support_iff.mpr hne))
    dsimp [eIns]
    have hdisj : Disjoint (Finsupp.single a k).support c'.support := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hva : v = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hv1)
      rw [hva] at hv2
      exact ha (hc' hv2)
    rw [Finsupp.prod_add_index_of_disjoint hdisj]
    have hsingle : (Finsupp.single a k).prod (fun v e => f v ^ e) = f a ^ k :=
      Finsupp.prod_single_index (pow_zero (f a))
    rw [hsingle]

/-- **General `Finsupp` Euler-product convergence theorem**:
if `‖f v‖ < 1` for every `v : α` and `c ↦ ‖c.prod (fun v e => f v ^ e)‖` is summable over
`α →₀ ℕ`, then `∏' v : α, (1 - f v)⁻¹` converges unconditionally (`HasProd`) to
`∑' c : α →₀ ℕ, c.prod (fun v e => f v ^ e)`. -/
theorem hasProd_finsupp_eulerProduct {α : Type*}
    (f : α → ℂ) (hnorm : ∀ v : α, ‖f v‖ < 1)
    (hsum : Summable (fun c : α →₀ ℕ => ‖c.prod (fun v e => f v ^ e)‖)) :
    HasProd (fun v : α => (1 - f v)⁻¹)
      (∑' c : α →₀ ℕ, c.prod (fun v e => f v ^ e)) := by
  classical
  let g : (α →₀ ℕ) → ℂ := fun c => c.prod (fun v e => f v ^ e)
  have hg_sum : Summable g := hsum.of_norm
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  have htend :
      Tendsto (fun T : Finset (α →₀ ℕ) => ∑ c ∈ T, ‖g c‖)
        atTop (𝓝 (∑' c : α →₀ ℕ, ‖g c‖)) := hsum.hasSum
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend (ε / 2) (half_pos hε)
  have htail_T₀ : (∑' c : α →₀ ℕ, ‖g c‖) - (∑ c ∈ T₀, ‖g c‖) < ε / 2 := by
    have hdist := hT₀ T₀ (le_refl T₀)
    rw [Real.dist_eq] at hdist
    have hle : (∑ c ∈ T₀, ‖g c‖) ≤ ∑' c : α →₀ ℕ, ‖g c‖ :=
      hsum.sum_le_tsum T₀ (fun _ _ => norm_nonneg _)
    rw [abs_of_nonpos (by linarith)] at hdist
    linarith
  let S₀ : Finset α := T₀.biUnion Finsupp.support
  refine ⟨S₀, fun S hS => ?_⟩
  rw [dist_eq_norm, prod_inv_one_sub_eq_tsum_finsupp_supported f hnorm hsum S]
  let P : Set (α →₀ ℕ) := {c : α →₀ ℕ | c.support ⊆ S}
  have hsplit_g :
      (∑' c : α →₀ ℕ, g c) = (∑' c : P, g c.1) + (∑' c : ↥Pᶜ, g c.1) :=
    (hg_sum.tsum_subtype_add_tsum_subtype_compl P).symm
  have hdiff_eq :
      (∑' c : P, g c.1) - (∑' c : α →₀ ℕ, g c) = -(∑' c : ↥Pᶜ, g c.1) := by
    rw [hsplit_g]; ring
  change ‖(∑' c : P, g c.1) - (∑' c : α →₀ ℕ, g c)‖ < ε
  rw [hdiff_eq, norm_neg]
  have hnorm_le_tsum : ‖∑' c : ↥Pᶜ, g c.1‖ ≤ ∑' c : ↥Pᶜ, ‖g c.1‖ :=
    norm_tsum_le_tsum_norm (hsum.subtype Pᶜ)
  have hT₀_in_P : ∀ c ∈ T₀, c ∈ P := by
    intro c hc v hv
    exact hS (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
  let T₀P : Finset P := T₀.attach.map
    ⟨fun x => ⟨x.1, hT₀_in_P x.1 x.2⟩, fun _ _ hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
  have hsum_T₀_le_P : (∑ c ∈ T₀, ‖g c‖) ≤ ∑' c : P, ‖g c.1‖ := by
    have heq_T₀ : (∑ c ∈ T₀, ‖g c‖) = ∑ x ∈ T₀P, ‖g x.1‖ := by
      dsimp [T₀P]
      rw [Finset.sum_map]
      exact (Finset.sum_attach T₀ (fun c => ‖g c‖)).symm
    rw [heq_T₀]
    exact (hsum.subtype P).sum_le_tsum T₀P (fun _ _ => norm_nonneg _)
  have hsplit_norm :
      (∑' c : α →₀ ℕ, ‖g c‖) = (∑' c : P, ‖g c.1‖) + (∑' c : ↥Pᶜ, ‖g c.1‖) :=
    (hsum.tsum_subtype_add_tsum_subtype_compl P).symm
  have hcompl_lt : (∑' c : ↥Pᶜ, ‖g c.1‖) < ε / 2 := by linarith
  linarith

end FinsuppEulerProduct

section DedekindZetaEulerProduct

/-- For every number field `F` and every `s : ℂ` with `1 < s.re`, the defining `LSeries` of
`NumberField.dedekindZeta F s` converges absolutely (`LSeriesSummable`). -/
theorem dedekindZeta_lseriesSummable (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s := by
  have hlim :
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n,
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
        atTop (𝓝 (dedekindZeta_residue F)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 1
    congr 1
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO :
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim)
  have hreal := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO
    (fun _ => Nat.cast_nonneg _) zero_le_one hs
  simpa using hreal

lemma natCast_pow_cpow_neg (m e : ℕ) (s : ℂ) :
    (((m ^ e : ℕ) : ℂ)) ^ (-s) = ((m : ℂ) ^ (-s)) ^ e := by
  induction e with
  | zero =>
    simp [Complex.one_cpow]
  | succ e ihe =>
    rw [pow_succ, pow_succ, Nat.cast_mul,
      ← Complex.ofReal_natCast (m ^ e), ← Complex.ofReal_natCast m,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ihe]

lemma idealFactorizationProd_ne_bot (F : Type*) [Field F] [NumberField F]
    (c : HeightOneSpectrum (𝓞 F) →₀ ℕ) :
    c.prod (fun v e => v.asIdeal ^ e) ≠ ⊥ := by
  classical
  rw [Finsupp.prod]
  induction c.support using Finset.induction with
  | empty =>
    simp
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    exact mul_ne_zero (pow_ne_zero (c v) v.ne_bot) ih

def idealFactorizationFwd (F : Type*) [Field F] [NumberField F]
    (c : HeightOneSpectrum (𝓞 F) →₀ ℕ) : {I : Ideal (𝓞 F) // I ≠ ⊥} :=
  ⟨c.prod (fun v e => v.asIdeal ^ e), idealFactorizationProd_ne_bot F c⟩

lemma idealFactorizationFwd_bijective (F : Type*) [Field F] [NumberField F] :
    Function.Bijective (idealFactorizationFwd F) := by
  classical
  let bwd : {I : Ideal (𝓞 F) // I ≠ ⊥} → (HeightOneSpectrum (𝓞 F) →₀ ℕ) := fun I =>
    let hfin : {v : HeightOneSpectrum (𝓞 F) |
        (Associates.mk v.asIdeal).count (Associates.mk I.1).factors ≠ 0}.Finite := by
      refine (Ideal.finite_factors I.2).subset fun v hv => ?_
      exact (Associates.count_ne_zero_iff_dvd I.2 v.irreducible).mp hv
    { support := hfin.toFinset
      toFun := fun v => (Associates.mk v.asIdeal).count (Associates.mk I.1).factors
      mem_support_toFun := fun v => by simp [Set.Finite.mem_toFinset] }
  have hright : Function.RightInverse bwd (idealFactorizationFwd F) := by
    intro I
    apply Subtype.ext
    dsimp [idealFactorizationFwd, bwd]
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization I.2]
    rw [finprod_eq_prod _ (Ideal.hasFiniteMulSupport I.2), Finsupp.prod]
    refine Finset.prod_congr ?_ (fun v _ => rfl)
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.mem_mulSupport,
      IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
    constructor
    · intro hne hp1
      apply hne
      have hv_ne_top : v.asIdeal ≠ ⊤ := v.isPrime.ne_top
      by_contra hc
      have hle : v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I.1).factors ≤
          v.asIdeal := Ideal.pow_le_self hc
      rw [Ideal.one_eq_top] at hp1
      rw [hp1] at hle
      exact hv_ne_top (top_le_iff.mp hle)
    · intro hp_ne1
      by_contra h0
      rw [h0, pow_zero] at hp_ne1
      exact hp_ne1 rfl
  have hleft : Function.LeftInverse bwd (idealFactorizationFwd F) := by
    intro c
    ext v
    dsimp [bwd]
    have hprod_ne : (idealFactorizationFwd F c).1 ≠ 0 := (idealFactorizationFwd F c).2
    have hdvd : v.asIdeal ^ c v ∣ (idealFactorizationFwd F c).1 := by
      dsimp [idealFactorizationFwd]
      rw [Finsupp.prod]
      by_cases hv : v ∈ c.support
      · exact Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ c w) hv
      · rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
        exact one_dvd _
    have hnot_dvd : ¬ (v.asIdeal ^ (c v + 1) ∣ (idealFactorizationFwd F c).1) := by
      dsimp [idealFactorizationFwd]
      rw [Finsupp.prod]
      by_cases hv : v ∈ c.support
      · rw [← Finset.mul_prod_erase c.support (fun w => w.asIdeal ^ c w) hv, pow_add, pow_one]
        intro hcontr
        have hvc_ne : v.asIdeal ^ c v ≠ 0 := pow_ne_zero _ v.ne_bot
        have hdvd_rest : v.asIdeal ∣ ∏ w ∈ c.support.erase v, w.asIdeal ^ c w :=
          (mul_dvd_mul_iff_left hvc_ne).mp hcontr
        have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
        obtain ⟨w, hw, hvw_pow⟩ := Prime.exists_mem_finset_dvd hv_prime hdvd_rest
        have hw_prime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
        have hvw := Prime.dvd_of_dvd_pow hv_prime hvw_pow
        rw [Prime.dvd_prime_iff_associated hv_prime hw_prime, associated_iff_eq] at hvw
        exact (Finset.mem_erase.mp hw).1 (HeightOneSpectrum.ext hvw.symm)
      · have hcv0 : c v = 0 := Finsupp.notMem_support_iff.mp hv
        rw [hcv0, zero_add, pow_one]
        intro hcontr
        have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
        obtain ⟨w, hw, hvw_pow⟩ := Prime.exists_mem_finset_dvd hv_prime hcontr
        have hw_prime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
        have hvw := Prime.dvd_of_dvd_pow hv_prime hvw_pow
        rw [Prime.dvd_prime_iff_associated hv_prime hw_prime, associated_iff_eq] at hvw
        exact hv (HeightOneSpectrum.ext hvw ▸ hw)
    have hv_irr : Irreducible (Associates.mk v.asIdeal) := v.associates_irreducible
    have hmk_ne : Associates.mk (idealFactorizationFwd F c).1 ≠ 0 :=
      Associates.mk_ne_zero.mpr hprod_ne
    rw [← Associates.mk_dvd_mk, Associates.mk_pow] at hdvd hnot_dvd
    simp only [Associates.dvd_eq_le] at hdvd hnot_dvd
    rw [Associates.prime_pow_dvd_iff_le hmk_ne hv_irr] at hdvd hnot_dvd
    omega
  exact ⟨hleft.injective, hright.surjective⟩

/-- Unique prime-ideal factorization equivalence `(HeightOneSpectrum (𝓞 F) →₀ ℕ) ≃ {I : Ideal (𝓞 F) // I ≠ ⊥}`
for the ring of integers of a number field `F`, compatible with `Ideal.absNorm` (packaged
existentially so downstream `tsum`/`Summable` rewrites never unfold `Equiv.ofBijective`). -/
lemma exists_idealFactorizationEquiv (F : Type*) [Field F] [NumberField F] :
    ∃ e : (HeightOneSpectrum (𝓞 F) →₀ ℕ) ≃ {I : Ideal (𝓞 F) // I ≠ ⊥},
      ∀ c : HeightOneSpectrum (𝓞 F) →₀ ℕ,
        Ideal.absNorm (e c).1 = c.prod (fun v m => (Ideal.absNorm v.asIdeal) ^ m) := by
  refine ⟨Equiv.ofBijective (idealFactorizationFwd F) (idealFactorizationFwd_bijective F),
    fun c => ?_⟩
  change Ideal.absNorm (c.prod (fun v m => v.asIdeal ^ m)) = _
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => map_pow Ideal.absNorm v.asIdeal (c v)

/-- **Unconditional Euler-product representation of `NumberField.dedekindZeta`**:
for every number field `F` and every `s : ℂ` with `1 < s.re`,
`∏' w : HeightOneSpectrum (𝓞 F), (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹` converges (`HasProd`)
to `NumberField.dedekindZeta F s`. -/
theorem hasProd_dedekindZeta_eulerProduct (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun w : HeightOneSpectrum (𝓞 F) => (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta F s) := by
  classical
  have hLsum : LSeriesSummable
      (fun n ↦ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s :=
    dedekindZeta_lseriesSummable F hs
  let termI : {I : Ideal (𝓞 F) // I ≠ ⊥} → ℂ := fun I => (Ideal.absNorm I.1 : ℂ) ^ (-s)
  let fibN : {I : Ideal (𝓞 F) // I ≠ ⊥} ≃
      Σ n : ℕ, {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} :=
    { toFun := fun I => ⟨Ideal.absNorm I.1, ⟨I.1, I.2, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨n, ⟨I, hI, rfl⟩⟩
        rfl }
  have hfib_sum_norm : ∀ n : ℕ,
      (∑' x : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n}, ‖termI ⟨x.1, x.2.1⟩‖) =
        ‖LSeries.term (fun k ↦ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℂ)) s n‖ := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = 0} :=
        ⟨fun x => x.2.1 (Ideal.absNorm_eq_zero_iff.mp x.2.2)⟩
      simp [LSeries.term]
    · have hfin_set : {I : Ideal (𝓞 F) | Ideal.absNorm I = n}.Finite :=
        Ideal.finite_setOfPred_absNorm_eq n
      let eSub : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} ≃
          {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
        { toFun := fun x => ⟨x.1, x.2.2⟩
          invFun := fun y =>
            ⟨y.1, fun hbot => hn0 (y.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hbot)), y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let _ : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
        @Fintype.ofFinite _ hfin_set.to_subtype
      let _ : Fintype {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} :=
        Fintype.ofEquiv _ eSub.symm
      rw [tsum_fintype]
      have hconst : ∀ x : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n},
          ‖termI ⟨x.1, x.2.1⟩‖ = ‖(n : ℂ) ^ (-s)‖ := by
        intro x
        dsimp [termI]
        rw [x.2.2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_congr eSub, ← Nat.card_eq_fintype_card]
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv, norm_mul,
        Complex.norm_natCast]
  have htermI_summable_norm : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => ‖termI I‖) := by
    rw [← fibN.symm.summable_iff]
    change Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} =>
      ‖termI (fibN.symm p)‖)
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · by_cases hn0 : n = 0
      · subst hn0
        have : IsEmpty {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = 0} :=
          ⟨fun x => x.2.1 (Ideal.absNorm_eq_zero_iff.mp x.2.2)⟩
        exact summable_empty
      · have hfin_set : {I : Ideal (𝓞 F) | Ideal.absNorm I = n}.Finite :=
          Ideal.finite_setOfPred_absNorm_eq n
        have : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := hfin_set.to_subtype
        have : Finite {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} :=
          Finite.of_injective (fun x => (⟨x.1, x.2.2⟩ : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}))
            (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
        exact Summable.of_finite
    · dsimp [fibN]
      simp_rw [hfib_sum_norm]
      exact hLsum.norm
  have hzeta_eq_tsum_I :
      NumberField.dedekindZeta F s = ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, termI I := by
    unfold NumberField.dedekindZeta LSeries
    rw [← fibN.symm.tsum_eq]
    have hsum_sigma : Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} =>
        termI (fibN.symm p)) :=
      (fibN.symm.summable_iff.mpr htermI_summable_norm.of_norm)
    rw [hsum_sigma.tsum_sigma']
    · refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0
        have : IsEmpty {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = 0} :=
          ⟨fun x => x.2.1 (Ideal.absNorm_eq_zero_iff.mp x.2.2)⟩
        simp [LSeries.term]
      · have hfin_set : {I : Ideal (𝓞 F) | Ideal.absNorm I = n}.Finite :=
          Ideal.finite_setOfPred_absNorm_eq n
        let eSub : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} ≃
            {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
          { toFun := fun x => ⟨x.1, x.2.2⟩
            invFun := fun y =>
              ⟨y.1, fun hbot => hn0 (y.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hbot)), y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let _ : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
          @Fintype.ofFinite _ hfin_set.to_subtype
        let _ : Fintype {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n} :=
          Fintype.ofEquiv _ eSub.symm
        rw [tsum_fintype]
        have hconst : ∀ x : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ Ideal.absNorm I = n},
            termI (fibN.symm ⟨n, x⟩) = (n : ℂ) ^ (-s) := by
          intro x
          dsimp [termI, fibN]
          rw [x.2.2]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_congr eSub, ← Nat.card_eq_fintype_card,
          LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    · intro n
      exact (hsum_sigma.comp_injective sigma_mk_injective)
  obtain ⟨eFact, heFact_norm⟩ := exists_idealFactorizationEquiv F
  let fw : HeightOneSpectrum (𝓞 F) → ℂ := fun w => (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)
  have hfw_norm : ∀ w : HeightOneSpectrum (𝓞 F), ‖fw w‖ < 1 := by
    intro w
    have hw_gt_one : 1 < Ideal.absNorm w.asIdeal := by
      have hw_ne_zero : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
      have hw_ne_one : Ideal.absNorm w.asIdeal ≠ 1 :=
        mt Ideal.absNorm_eq_one_iff.mp w.isPrime.ne_top
      omega
    dsimp [fw]
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < Ideal.absNorm w.asIdeal) (-s),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hw_gt_one) (by linarith)
  have hterm_eq_prod : ∀ c : HeightOneSpectrum (𝓞 F) →₀ ℕ,
      termI (eFact c) = c.prod (fun w e => fw w ^ e) := by
    intro c
    dsimp [termI]
    rw [heFact_norm c, Finsupp.prod, Finsupp.prod]
    induction c.support using Finset.induction with
    | empty =>
      simp [Complex.one_cpow]
    | insert w S' hw ihS =>
      rw [Finset.prod_insert hw, Finset.prod_insert hw, Nat.cast_mul,
        ← Complex.ofReal_natCast (Ideal.absNorm w.asIdeal ^ c w),
        ← Complex.ofReal_natCast (∏ u ∈ S', Ideal.absNorm u.asIdeal ^ c u),
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s),
        Complex.ofReal_natCast, Complex.ofReal_natCast, ihS]
      congr 1
      exact natCast_pow_cpow_neg (Ideal.absNorm w.asIdeal) (c w) s
  have hc_summable :
      Summable (fun c : HeightOneSpectrum (𝓞 F) →₀ ℕ => ‖c.prod (fun w e => fw w ^ e)‖) := by
    have hcomp :
        (fun c : HeightOneSpectrum (𝓞 F) →₀ ℕ => ‖c.prod (fun w e => fw w ^ e)‖) =
          (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => ‖termI I‖) ∘ eFact := by
      funext c
      change ‖c.prod (fun w e => fw w ^ e)‖ = ‖termI (eFact c)‖
      rw [hterm_eq_prod c]
    rw [hcomp]
    exact eFact.summable_iff.mpr htermI_summable_norm
  rw [hzeta_eq_tsum_I, ← eFact.tsum_eq]
  simp_rw [hterm_eq_prod]
  exact hasProd_finsupp_eulerProduct fw hfw_norm hc_summable

private lemma heightOne_comap_ne_bot {K M : Type}
    [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (w : HeightOneSpectrum (𝓞 M)) :
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
  intro hbot
  apply w.ne_bot
  have hmem : (Ideal.absNorm w.asIdeal : 𝓞 M) ∈ w.asIdeal := by
    simpa using Ideal.absNorm_mem w.asIdeal
  have hmemK : (Ideal.absNorm w.asIdeal : 𝓞 K) ∈
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hmem
  rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff] at hmemK
  exact hmemK

private def heightOneComap (K M : Type)
    [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (w : HeightOneSpectrum (𝓞 M)) : HeightOneSpectrum (𝓞 K) :=
  ⟨w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)),
   Ideal.IsPrime.comap (algebraMap (𝓞 K) (𝓞 M)),
   heightOne_comap_ne_bot w⟩

private lemma heightOneComap_fiber_finite {K M : Type}
    [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (v : HeightOneSpectrum (𝓞 K)) :
    (heightOneComap K M ⁻¹' {v}).Finite := by
  have hn0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have hmap_ne_bot : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) v.asIdeal ≠ ⊥ := by
    intro hbot
    have hmemK : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal := by
      simpa using Ideal.absNorm_mem v.asIdeal
    have hmemM : (Ideal.absNorm v.asIdeal : 𝓞 M) ∈
        Ideal.map (algebraMap (𝓞 K) (𝓞 M)) v.asIdeal := by
      rw [← map_natCast (algebraMap (𝓞 K) (𝓞 M))]
      exact Ideal.mem_map_of_mem _ hmemK
    rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at hmemM
    exact hn0 hmemM
  refine (Ideal.finite_factors hmap_ne_bot).subset fun w hw => ?_
  have hcomap : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal hw
  change w.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) v.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hcomap]

/-- Finite-fiber `HasProd` grouping for any topological commutative monoid (requiring no
`CommGroup` or `UniformSpace`, hence valid directly on `(ℂ, *)`): if `HasProd f a` and every fiber
`g ⁻¹' {c}` of `g : β → γ` is finite, then `HasProd (fun c => ∏' b : g ⁻¹' {c}, f b) a`. -/
lemma hasProd_fiberwise_of_finite_fibers {α β γ : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : β → α} {a : α} (hf : HasProd f a) (g : β → γ)
    (hfin : ∀ c : γ, (g ⁻¹' {c}).Finite) :
    HasProd (fun c : γ => ∏' b : g ⁻¹' {c}, f b) a := by
  classical
  rw [HasProd, SummationFilter.unconditional, Filter.tendsto_atTop'] at hf ⊢
  intro U hU
  obtain ⟨S₀, hS₀⟩ := hf U hU
  refine ⟨S₀.image g, fun C hC => ?_⟩
  let F : γ → Finset β := fun c => (hfin c).toFinset
  have hS₀_sub : S₀ ⊆ C.biUnion F := by
    intro b hb
    refine Finset.mem_biUnion.mpr ⟨g b, hC (Finset.mem_image_of_mem g hb), ?_⟩
    exact (hfin (g b)).mem_toFinset.mpr rfl
  have hdisj : (C : Set γ).PairwiseDisjoint F := by
    intro c₁ _ c₂ _ hne
    change Disjoint (F c₁) (F c₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    have h₁ : g b = c₁ := (hfin c₁).mem_toFinset.mp hb₁
    have h₂ : g b = c₂ := (hfin c₂).mem_toFinset.mp hb₂
    exact hne (h₁.symm.trans h₂)
  have hprod_eq :
      (∏ c ∈ C, ∏' b : g ⁻¹' {c}, f b.1) = ∏ b ∈ C.biUnion F, f b := by
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun c _ => ?_
    let e : (g ⁻¹' {c}) ≃ {b // b ∈ F c} :=
      { toFun := fun b => ⟨b.1, (hfin c).mem_toFinset.mpr b.2⟩
        invFun := fun b => ⟨b.1, (hfin c).mem_toFinset.mp b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let _ : Fintype (g ⁻¹' {c}) := Fintype.ofEquiv _ e.symm
    rw [tprod_fintype]
    exact (Fintype.prod_equiv e (fun b => f b.1) (fun b : {b // b ∈ F c} => f b.1)
      (fun _ => rfl)).trans (Finset.prod_coe_sort (F c) f)
  rw [hprod_eq]
  exact hS₀ (C.biUnion F) hS₀_sub

private lemma heightOneComap_fiber_tprod_eq_finprod {K M : Type}
    [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (∏' w : heightOneComap K M ⁻¹' {v},
        (1 - (Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s))⁻¹) =
      (∏ᶠ w : {w : HeightOneSpectrum (𝓞 M) //
          w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal},
        (1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (w.1.asIdeal.inertiaDeg (𝓞 K))))⁻¹ := by
  classical
  have : Finite (heightOneComap K M ⁻¹' {v}) := (heightOneComap_fiber_finite v).to_subtype
  let Wv := {w : HeightOneSpectrum (𝓞 M) //
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal}
  let eFib : (heightOneComap K M ⁻¹' {v}) ≃ Wv :=
    { toFun := fun w => ⟨w.1, congrArg HeightOneSpectrum.asIdeal w.2⟩
      invFun := fun w => ⟨w.1, HeightOneSpectrum.ext w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype (heightOneComap K M ⁻¹' {v}) := Fintype.ofFinite _
  let _ : Fintype Wv := Fintype.ofEquiv _ eFib
  rw [tprod_fintype, finprod_eq_prod_of_fintype, ← Finset.prod_inv_distrib]
  refine Fintype.prod_equiv eFib _ _ fun w => ?_
  congr 1
  congr 1
  have hcomap : w.1.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal w.2
  have : w.1.asIdeal.LiesOver v.asIdeal := ⟨hcomap.symm⟩
  have hnorm_pow :
      Ideal.absNorm v.asIdeal ^ w.1.asIdeal.inertiaDeg (𝓞 K) = Ideal.absNorm w.1.asIdeal :=
    Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := w.1.asIdeal)
  dsimp [eFib]
  rw [← hnorm_pow]
  exact natCast_pow_cpow_neg (Ideal.absNorm v.asIdeal) (w.1.asIdeal.inertiaDeg (𝓞 K)) s

/-- **Tower Euler-product bridge between `cosetPermRep` and `NumberField.dedekindZeta`**:
for any tower of number fields `K → M → L` (`K M L : Type`) with `[IsGalois K L]`, let
`H = (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range`.
For any local Euler-factor family `P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ` satisfying
`∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[K] L) H) v (P v)` and any `s : ℂ` with `1 < s.re`,
`HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (NumberField.dedekindZeta M s)`. -/
theorem hasProd_dedekindZeta_tower_cosetPermRep {K M L : Type}
    [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [IsGalois K L]
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP : ∀ v, IsEulerFactor
      (cosetPermRep (L ≃ₐ[K] L)
        ((AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range))
      v (P v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 K) => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (NumberField.dedekindZeta M s) := by
  have hfib := hasProd_fiberwise_of_finite_fibers
    (hasProd_dedekindZeta_eulerProduct M hs) (heightOneComap K M) heightOneComap_fiber_finite
  have hfun_eq :
      (fun v : HeightOneSpectrum (𝓞 K) => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
        fun v : HeightOneSpectrum (𝓞 K) =>
          ∏' w : heightOneComap K M ⁻¹' {v}, (1 - (Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    have hP_eq := isEulerFactor_unique _ v (hP v)
      (isEulerFactor_cosetPermRep_tower (K := K) (M := M) (L := L) v)
    rw [heightOneComap_fiber_tprod_eq_finprod v s, hP_eq]
  rw [hfun_eq]
  exact hfib

end DedekindZetaEulerProduct

section SemisimpleArtinHolomorphy

private lemma subrepresentation_isCompl_toSubmodule {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {W₁ W₂ : Subrepresentation ρ} (h : IsCompl W₁ W₂) :
    IsCompl W₁.toSubmodule W₂.toSubmodule := by
  have hd := h.1
  have hc := h.2
  rw [disjoint_iff] at hd
  rw [codisjoint_iff] at hc
  exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hd),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc)⟩

/-- **Maschke semisimple decomposition theorem for Artin `L`-series of invariant-free
representations**: assuming `ArtinConjecture`, for **every** finite-dimensional representation
`ρ : Representation ℂ (L ≃ₐ[K] L) V` (`V : Type`) with `Representation.invariants ρ = ⊥` (no
irreducibility hypothesis required), and every local Euler-factor family
`P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ` satisfying `∀ v, IsEulerFactor ρ v (P v)`, there exists an
entire function `f : ℂ → ℂ` (`Differentiable ℂ f`) whose values at `1 < s.re` are the Euler
products `∏' v, (P v ((N v)^(-s)))⁻¹`. -/
theorem artinConjecture_entire_of_invariants_eq_bot (hArtin : ArtinConjecture) :
    ∀ (n : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L]
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (ρ : Representation ℂ (L ≃ₐ[K] L) V),
        Representation.invariants ρ = ⊥ →
        ∀ (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
          (∀ v, IsEulerFactor ρ v (P v)) →
          ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
            HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K L _ _ _ _ _ _ V _ _ _ hrank ρ hinv P hP
    by_cases hnt : Nontrivial V
    · by_cases hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤
      · have hne_one : ∃ g : L ≃ₐ[K] L, ρ g ≠ 1 := by
          by_contra hall_one
          push Not at hall_one
          obtain ⟨x, hx⟩ := exists_ne (0 : V)
          have hmem : x ∈ Representation.invariants ρ := fun g => by
            rw [hall_one g, Module.End.one_apply]
          rw [hinv, Submodule.mem_bot] at hmem
          exact hx hmem
        exact (hArtin K L V ρ hnt hirr hne_one).2 P hP
      · push Not at hirr
        rcases hirr with ⟨W₁_mod, hW₁_inv, hW₁_ne_bot, hW₁_ne_top⟩
        let W₁ : Subrepresentation ρ := ⟨W₁_mod, fun g _ hx => hW₁_inv g _ hx⟩
        obtain ⟨W₂, hcompl_sub⟩ := exists_isCompl W₁
        have hcompl : IsCompl W₁.toSubmodule W₂.toSubmodule :=
          subrepresentation_isCompl_toSubmodule hcompl_sub
        have hW₂_ne_bot : W₂.toSubmodule ≠ ⊥ := by
          intro hbot
          have hsup : W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤ := hcompl.sup_eq_top
          rw [hbot, sup_bot_eq] at hsup
          exact hW₁_ne_top hsup
        have hpos₁ : 0 < Module.finrank ℂ W₁.toSubmodule := by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁_ne_bot
          exact ⟨⟨x, hxW⟩, fun h => hx0 (congrArg Subtype.val h)⟩
        have hpos₂ : 0 < Module.finrank ℂ W₂.toSubmodule := by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₂_ne_bot
          exact ⟨⟨x, hxW⟩, fun h => hx0 (congrArg Subtype.val h)⟩
        let eProd : (W₁.toSubmodule × W₂.toSubmodule) ≃ₗ[ℂ] V :=
          Submodule.prodEquivOfIsCompl W₁.toSubmodule W₂.toSubmodule hcompl
        have hrank_sum :
            Module.finrank ℂ W₁.toSubmodule + Module.finrank ℂ W₂.toSubmodule = n := by
          rw [← hrank, ← eProd.finrank_eq, Module.finrank_prod]
        have hlt₁ : Module.finrank ℂ W₁.toSubmodule < n := by omega
        have hlt₂ : Module.finrank ℂ W₂.toSubmodule < n := by omega
        have hinv₁ : Representation.invariants W₁.toRepresentation = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hxV : (x : V) ∈ Representation.invariants ρ := fun g =>
            congrArg Subtype.val (hx g)
          rw [hinv, Submodule.mem_bot] at hxV
          rw [Submodule.mem_bot]
          exact Subtype.ext hxV
        have hinv₂ : Representation.invariants W₂.toRepresentation = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hxV : (x : V) ∈ Representation.invariants ρ := fun g =>
            congrArg Subtype.val (hx g)
          rw [hinv, Submodule.mem_bot] at hxV
          rw [Submodule.mem_bot]
          exact Subtype.ext hxV
        let P₁ := canonicalEulerFactor W₁.toRepresentation
        let P₂ := canonicalEulerFactor W₂.toRepresentation
        obtain ⟨f₁, hf₁_diff, hf₁_prod⟩ :=
          ih (Module.finrank ℂ W₁.toSubmodule) hlt₁ K L W₁.toSubmodule rfl
            W₁.toRepresentation hinv₁ P₁ (canonicalEulerFactor_spec _)
        obtain ⟨f₂, hf₂_diff, hf₂_prod⟩ :=
          ih (Module.finrank ℂ W₂.toSubmodule) hlt₂ K L W₂.toSubmodule rfl
            W₂.toRepresentation hinv₂ P₂ (canonicalEulerFactor_spec _)
        have heProd_eq : ∀ (g : L ≃ₐ[K] L) (p : W₁.toSubmodule × W₂.toSubmodule),
            eProd ((W₁.toRepresentation.prod W₂.toRepresentation) g p) = ρ g (eProd p) := by
          intro g p
          change (ρ g p.1.1) + (ρ g p.2.1) = ρ g (p.1.1 + p.2.1)
          exact (map_add (ρ g) p.1.1 p.2.1).symm
        have hP_eq : ∀ v : HeightOneSpectrum (𝓞 K), ∀ z : ℂ,
            P v z = P₁ v z * P₂ v z := by
          intro v z
          have hprod_ef : IsEulerFactor (W₁.toRepresentation.prod W₂.toRepresentation) v
              (fun w => P₁ v w * P₂ v w) :=
            isEulerFactor_prod W₁.toRepresentation W₂.toRepresentation v
              (canonicalEulerFactor_spec _ v) (canonicalEulerFactor_spec _ v)
          have hV_ef : IsEulerFactor ρ v (fun w => P₁ v w * P₂ v w) :=
            isEulerFactor_congr_equiv _ _ eProd heProd_eq v hprod_ef
          exact congrFun (isEulerFactor_unique ρ v (hP v) hV_ef) z
        refine ⟨fun s => f₁ s * f₂ s, hf₁_diff.mul hf₂_diff, fun s hs => ?_⟩
        have hmul := (hf₁_prod s hs).mul (hf₂_prod s hs)
        have hfun :
            (fun v : HeightOneSpectrum (𝓞 K) =>
              (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
            (fun v : HeightOneSpectrum (𝓞 K) =>
              (P₁ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
                (P₂ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) := by
          funext v
          rw [hP_eq v, mul_inv]
        rwa [hfun]
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨fun _ => 1, differentiable_const 1, fun s _ => ?_⟩
      have hP1 : ∀ v : HeightOneSpectrum (𝓞 K), P v = fun _ => 1 := fun v =>
        isEulerFactor_unique ρ v (hP v) (isEulerFactor_subsingleton ρ v)
      have hterm1 : (fun v : HeightOneSpectrum (𝓞 K) =>
          (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun _ => 1 := by
        funext v
        rw [hP1 v, inv_one]
      rw [hterm1]
      exact hasProd_one

end SemisimpleArtinHolomorphy

section UnconditionalArtinToDedekind

/-- Alpöge's exact `DedekindConjecture.Quotient` proposition. -/
def DedekindQuotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s

/-- Alpöge's exact `DedekindConjecture.Compositum` proposition. -/
def DedekindCompositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta M s) =
          NumberField.dedekindZeta ↥(K ⊔ M) s * NumberField.dedekindZeta ↥(K ⊓ M) s

/-- Alpöge's exact `DedekindConjecture.Statement` proposition. -/
def DedekindConjectureStatement : Prop :=
  DedekindQuotient ∧ DedekindCompositum

/-- Zero-sum augmentation subrepresentation `V₀ = {φ : (G ⧸ H) → ℂ | ∑ x, φ x = 0}` of a coset
permutation module `cosetPermRep G H`, together with the equivariant decomposition
`ℂ × V₀ ≃ₗ[ℂ] ((G ⧸ H) → ℂ)` and triviality of `G`-invariants `V₀^G = ⊥`. -/
lemma cosetPermRep_augmentation_split {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    ∃ (V₀ : Subrepresentation (cosetPermRep G H))
      (e : (ℂ × V₀.toSubmodule) ≃ₗ[ℂ] ((G ⧸ H) → ℂ)),
      Representation.invariants V₀.toRepresentation = ⊥ ∧
      ∀ (g : G) (p : ℂ × V₀.toSubmodule),
        e (((1 : Representation ℂ G ℂ).prod V₀.toRepresentation) g p) =
          cosetPermRep G H g (e p) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let sumMap : ((G ⧸ H) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∑ x : G ⧸ H, φ x
      map_add' := fun φ₁ φ₂ => Finset.sum_add_distrib
      map_smul' := fun c φ => by simp [Finset.mul_sum] }
  have hsum_inv : ∀ (g : G) (φ : (G ⧸ H) → ℂ),
      sumMap (cosetPermRep G H g φ) = sumMap φ := by
    intro g φ
    dsimp [sumMap, cosetPermRep]
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ => rfl)
  let V₀ : Subrepresentation (cosetPermRep G H) :=
    { toSubmodule := LinearMap.ker sumMap
      apply_mem_toSubmodule := fun g φ hφ => by
        rw [LinearMap.mem_ker] at hφ ⊢
        rw [hsum_inv g φ, hφ] }
  set N : ℕ := Fintype.card (G ⧸ H)
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  -- Equivariant isomorphism `e : (ℂ × V₀) ≃ₗ[ℂ] ((G ⧸ H) → ℂ)`: `(c, ψ) ↦ (fun x => c + ψ x)`!
  let e : (ℂ × V₀.toSubmodule) ≃ₗ[ℂ] ((G ⧸ H) → ℂ) :=
    { toFun := fun p x => p.1 + p.2.1 x
      invFun := fun φ =>
        let avg : ℂ := (sumMap φ) / (N : ℂ)
        (avg,
         ⟨fun x => φ x - avg, by
           show (∑ x : G ⧸ H, (φ x - avg)) = 0
           rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
           change sumMap φ - (N : ℂ) * ((sumMap φ) / (N : ℂ)) = 0
           rw [mul_div_cancel₀ _ hN_ne, sub_self]⟩)
      left_inv := fun p => by
        have hp2 : (∑ x : G ⧸ H, p.2.1 x) = 0 := p.2.2
        have hsum_p : (∑ x : G ⧸ H, (p.1 + p.2.1 x)) / (N : ℂ) = p.1 := by
          rw [Finset.sum_add_distrib, hp2, add_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          exact mul_div_cancel_left₀ p.1 hN_ne
        ext
        · dsimp [sumMap]; exact hsum_p
        · dsimp [sumMap]; rw [hsum_p]; ring
      right_inv := fun φ => funext fun x => by dsimp; ring
      map_add' := fun p₁ p₂ => funext fun x => by dsimp; ring
      map_smul' := fun c p => funext fun x => by dsimp; ring }
  have hV₀_inv : Representation.invariants V₀.toRepresentation = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_bot]
    apply Subtype.ext
    let x₁ : G ⧸ H := ((1 : G) : G ⧸ H)
    have hconst : ∀ x : G ⧸ H, ψ.1 x = ψ.1 x₁ := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hfix : ψ.1 (g⁻¹ • ((g : G) : G ⧸ H)) = ψ.1 ((g : G) : G ⧸ H) :=
        congrFun (congrArg Subtype.val (hψ g)) ((g : G) : G ⧸ H)
      have hsmul : g⁻¹ • ((g : G) : G ⧸ H) = x₁ := by
        change ((g⁻¹ * g : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
        rw [inv_mul_cancel]
      rw [hsmul] at hfix
      exact hfix.symm
    have hsum_zero : (∑ x : G ⧸ H, ψ.1 x) = 0 := ψ.2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_zero
    have hx₁_zero : ψ.1 x₁ = 0 := (mul_eq_zero.mp hsum_zero).resolve_left hN_ne
    funext x
    rw [hconst x, hx₁_zero]
    rfl
  refine ⟨V₀, e, hV₀_inv, fun g p => funext fun x => rfl⟩

/-- **Unconditional `ArtinConjecture → DedekindQuotient` reduction**:
under Alpöge's exact `ArtinConjecture`, for every finite extension `K / k` of number fields
(`k K : Type`), `NumberField.dedekindZeta K s / NumberField.dedekindZeta k s` extends to an entire
function `g : ℂ → ℂ` satisfying `g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s`
for all `1 < s.re`. -/
private lemma exists_galois_closure_tower (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : Algebra K L) (_ : IsScalarTower k K L), IsGalois k L := by
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let embK : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure k) := embK.toRingHom.toAlgebra
  have : IsScalarTower k K (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x => (embK.commutes x).symm
  have : NumberField ↥(IntermediateField.normalClosure k K (AlgebraicClosure k)) :=
    NumberField.of_module_finite k ↥(IntermediateField.normalClosure k K (AlgebraicClosure k))
  have hgal : IsGalois k ↥(IntermediateField.normalClosure k K (AlgebraicClosure k)) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  exact ⟨↥(IntermediateField.normalClosure k K (AlgebraicClosure k)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hgal⟩

theorem artinConjecture_implies_dedekindQuotient (hArtin : ArtinConjecture) :
    DedekindQuotient := by
  intro k K _ _ _ _ _
  obtain ⟨L, _, _, _, _, _, _⟩ := exists_galois_closure_tower k K
  let H : Subgroup (L ≃ₐ[k] L) :=
    (AlgEquiv.restrictScalarsHom k : (L ≃ₐ[K] L) →* (L ≃ₐ[k] L)).range
  obtain ⟨V₀, eSplit, hV₀_inv, heSplit_eq⟩ := cosetPermRep_augmentation_split H
  let P₀ := canonicalEulerFactor V₀.toRepresentation
  obtain ⟨g, hg_diff, hg_prod⟩ :=
    artinConjecture_entire_of_invariants_eq_bot hArtin
      (Module.finrank ℂ V₀.toSubmodule) k L V₀.toSubmodule rfl
      V₀.toRepresentation hV₀_inv P₀ (canonicalEulerFactor_spec _)
  let Pcoset : HeightOneSpectrum (𝓞 k) → ℂ → ℂ := fun v z => (1 - z) * P₀ v z
  have hPcoset_ef : ∀ v : HeightOneSpectrum (𝓞 k),
      IsEulerFactor (cosetPermRep (L ≃ₐ[k] L) H) v (Pcoset v) := by
    intro v
    have hprod_ef :
        IsEulerFactor ((1 : Representation ℂ (L ≃ₐ[k] L) ℂ).prod V₀.toRepresentation) v
          (Pcoset v) :=
      isEulerFactor_prod (1 : Representation ℂ (L ≃ₐ[k] L) ℂ) V₀.toRepresentation v
        (isEulerFactor_trivial_one (K := k) (L := L) v)
        (canonicalEulerFactor_spec _ v)
    exact isEulerFactor_congr_equiv _ _ eSplit heSplit_eq v hprod_ef
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  have hzeta_k := hasProd_dedekindZeta_eulerProduct k hs
  have hzeta_K := hasProd_dedekindZeta_tower_cosetPermRep
    (K := k) (M := K) (L := L) Pcoset hPcoset_ef hs
  have hmul := (hg_prod s hs).mul hzeta_k
  have hmul_eq : HasProd
      (fun v : HeightOneSpectrum (𝓞 k) => (Pcoset v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (g s * NumberField.dedekindZeta k s) := by
    have hfun :
        (fun v : HeightOneSpectrum (𝓞 k) =>
          (Pcoset v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
        (fun v : HeightOneSpectrum (𝓞 k) =>
          (P₀ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) := by
      funext v
      dsimp [Pcoset]
      rw [mul_comm (1 - _), mul_inv]
    rwa [hfun]
  exact hmul_eq.unique hzeta_K

/-- **Exact coset-module Maschke splitting for arbitrary subgroup pairs**:
for any finite group `G : Type` and any pair of subgroups `H₁ H₂ : Subgroup G`, let
`ρB = (cosetPermRep G H₁).prod (cosetPermRep G H₂)`,
`ρD = cosetPermRep G (H₁ ⊓ H₂)`, and `ρC = cosetPermRep G (H₁ ⊔ H₂)`.
Through the exact `G`-equivariant pullback–difference sequence
`0 → ℂ[G ⧸ (H₁ ⊔ H₂)] → ℂ[G ⧸ H₁] ⊕ ℂ[G ⧸ H₂] → ℂ[G ⧸ (H₁ ⊓ H₂)]`
and Maschke complementation, there exists a subrepresentation `W : Subrepresentation ρD` with
`Representation.invariants W.toRepresentation = ⊥` and a `G`-equivariant linear isomorphism
`(((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) × W.toSubmodule ≃ₗ[ℂ]
  (((G ⧸ (H₁ ⊓ H₂)) → ℂ) × ((G ⧸ (H₁ ⊔ H₂)) → ℂ))`. -/
lemma compositum_cosetPermRep_split {G : Type} [Group G] [Finite G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Subrepresentation (cosetPermRep G (H₁ ⊓ H₂)))
      (e : ((((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) × W.toSubmodule) ≃ₗ[ℂ]
        (((G ⧸ (H₁ ⊓ H₂)) → ℂ) × ((G ⧸ (H₁ ⊔ H₂)) → ℂ))),
      Representation.invariants W.toRepresentation = ⊥ ∧
      ∀ (g : G) (u : (((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) × W.toSubmodule),
        e ((((cosetPermRep G H₁).prod (cosetPermRep G H₂)).prod W.toRepresentation) g u) =
          ((cosetPermRep G (H₁ ⊓ H₂)).prod (cosetPermRep G (H₁ ⊔ H₂))) g (e u) := by
  let p₁ : G ⧸ (H₁ ⊓ H₂) → G ⧸ H₁ :=
    Quotient.lift (fun g : G => (g : G ⧸ H₁)) fun a b hab =>
      QuotientGroup.eq.mpr ((Subgroup.mem_inf.mp (QuotientGroup.leftRel_apply.mp hab)).1)
  let p₂ : G ⧸ (H₁ ⊓ H₂) → G ⧸ H₂ :=
    Quotient.lift (fun g : G => (g : G ⧸ H₂)) fun a b hab =>
      QuotientGroup.eq.mpr ((Subgroup.mem_inf.mp (QuotientGroup.leftRel_apply.mp hab)).2)
  let q₁ : G ⧸ H₁ → G ⧸ (H₁ ⊔ H₂) :=
    Quotient.lift (fun g : G => (g : G ⧸ (H₁ ⊔ H₂))) fun a b hab =>
      QuotientGroup.eq.mpr ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) (QuotientGroup.leftRel_apply.mp hab))
  let q₂ : G ⧸ H₂ → G ⧸ (H₁ ⊔ H₂) :=
    Quotient.lift (fun g : G => (g : G ⧸ (H₁ ⊔ H₂))) fun a b hab =>
      QuotientGroup.eq.mpr ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) (QuotientGroup.leftRel_apply.mp hab))
  have hp₁_smul : ∀ (g : G) (z : G ⧸ (H₁ ⊓ H₂)), p₁ (g • z) = g • p₁ z := by
    intro g z; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z; rfl
  have hp₂_smul : ∀ (g : G) (z : G ⧸ (H₁ ⊓ H₂)), p₂ (g • z) = g • p₂ z := by
    intro g z; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z; rfl
  have hq₁_smul : ∀ (g : G) (x : G ⧸ H₁), q₁ (g • x) = g • q₁ x := by
    intro g x; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  have hq₂_smul : ∀ (g : G) (y : G ⧸ H₂), q₂ (g • y) = g • q₂ y := by
    intro g y; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y; rfl
  let ρB := (cosetPermRep G H₁).prod (cosetPermRep G H₂)
  let ρC := cosetPermRep G (H₁ ⊔ H₂)
  let ρD := cosetPermRep G (H₁ ⊓ H₂)
  let j : ((G ⧸ (H₁ ⊔ H₂)) → ℂ) →ₗ[ℂ] (((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) :=
    { toFun := fun h => (fun x => h (q₁ x), fun y => h (q₂ y))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let α : (((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) →ₗ[ℂ] ((G ⧸ (H₁ ⊓ H₂)) → ℂ) :=
    { toFun := fun f z => f.1 (p₁ z) - f.2 (p₂ z)
      map_add' := fun f₁ f₂ => funext fun z => by dsimp; ring
      map_smul' := fun c f => funext fun z => by dsimp; ring }
  have hj_eq : ∀ (g : G) (h : (G ⧸ (H₁ ⊔ H₂)) → ℂ), j (ρC g h) = ρB g (j h) := by
    intro g h
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · change h (g⁻¹ • q₁ x) = h (q₁ (g⁻¹ • x)); rw [hq₁_smul]
    · change h (g⁻¹ • q₂ y) = h (q₂ (g⁻¹ • y)); rw [hq₂_smul]
  have hα_eq : ∀ (g : G) (f : ((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)),
      α (ρB g f) = ρD g (α f) := by
    intro g f
    funext z
    change f.1 (g⁻¹ • p₁ z) - f.2 (g⁻¹ • p₂ z) = f.1 (p₁ (g⁻¹ • z)) - f.2 (p₂ (g⁻¹ • z))
    rw [hp₁_smul, hp₂_smul]
  have hj_inj : Function.Injective j := by
    intro h₁ h₂ hjeq
    funext w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact congrFun (congrArg Prod.fst hjeq) (g : G ⧸ H₁)
  have hexact : LinearMap.ker α = LinearMap.range j := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      let F : G → ℂ := fun g => f.1 (g : G ⧸ H₁)
      have hF_eq₂ : ∀ g : G, F g = f.2 (g : G ⧸ H₂) := by
        intro g
        have hz := congrFun hf (g : G ⧸ (H₁ ⊓ H₂))
        exact sub_eq_zero.mp hz
      let SF : Subgroup G :=
        { carrier := {u : G | ∀ g : G, F (g * u) = F g}
          one_mem' := fun g => by rw [mul_one]
          mul_mem' := fun {u v} hu hv g => by rw [← mul_assoc, hv (g * u), hu g]
          inv_mem' := fun {u} hu g => by
            have h := hu (g * u⁻¹)
            rw [mul_assoc, inv_mul_cancel, mul_one] at h
            exact h.symm }
      have hsup_le : H₁ ⊔ H₂ ≤ SF := by
        refine sup_le ?_ ?_
        · intro u hu g
          dsimp [F]
          have hcos : ((g * u : G) : G ⧸ H₁) = (g : G ⧸ H₁) :=
            QuotientGroup.eq.mpr (by simpa [mul_assoc] using hu)
          rw [hcos]
        · intro u hu g
          rw [hF_eq₂ (g * u), hF_eq₂ g]
          have hcos : ((g * u : G) : G ⧸ H₂) = (g : G ⧸ H₂) :=
            QuotientGroup.eq.mpr (by simpa [mul_assoc] using hu)
          rw [hcos]
      let h : (G ⧸ (H₁ ⊔ H₂)) → ℂ :=
        Quotient.lift F fun a b hab => by
          have hmem : a⁻¹ * b ∈ SF := hsup_le (QuotientGroup.leftRel_apply.mp hab)
          have hmul := hmem a
          have hab_eq : a * (a⁻¹ * b) = b := by group
          rw [hab_eq] at hmul
          exact hmul.symm
      refine ⟨h, Prod.ext (funext fun x => ?_) (funext fun y => ?_)⟩
      · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl
      · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        exact hF_eq₂ g
    · rintro _ ⟨h, rfl⟩
      rw [LinearMap.mem_ker]
      funext z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      change h (g : G ⧸ (H₁ ⊔ H₂)) - h (g : G ⧸ (H₁ ⊔ H₂)) = 0
      exact sub_self _
  let K_sub : Subrepresentation ρB :=
    { toSubmodule := LinearMap.ker α
      apply_mem_toSubmodule := fun g f hf => by
        rw [LinearMap.mem_ker] at hf ⊢
        rw [hα_eq g f, hf, map_zero] }
  obtain ⟨R_sub, hcompl_KR_sub⟩ := exists_isCompl K_sub
  have hcompl_KR : IsCompl K_sub.toSubmodule R_sub.toSubmodule :=
    subrepresentation_isCompl_toSubmodule hcompl_KR_sub
  let I_sub : Subrepresentation ρD :=
    { toSubmodule := LinearMap.range α
      apply_mem_toSubmodule := by
        rintro g _ ⟨f, rfl⟩
        exact ⟨ρB g f, hα_eq g f⟩ }
  obtain ⟨W, hcompl_IW_sub⟩ := exists_isCompl I_sub
  have hcompl_IW : IsCompl I_sub.toSubmodule W.toSubmodule :=
    subrepresentation_isCompl_toSubmodule hcompl_IW_sub
  let eC : ((G ⧸ (H₁ ⊔ H₂)) → ℂ) ≃ₗ[ℂ] K_sub.toSubmodule :=
    (LinearEquiv.ofInjective j hj_inj).trans (LinearEquiv.ofEq _ _ hexact.symm)
  let αR : R_sub.toSubmodule →ₗ[ℂ] I_sub.toSubmodule :=
    { toFun := fun r => ⟨α r.1, ⟨r.1, rfl⟩⟩
      map_add' := fun r₁ r₂ => Subtype.ext (map_add α r₁.1 r₂.1)
      map_smul' := fun c r => Subtype.ext (map_smul α c r.1) }
  have hαR_inj : Function.Injective αR := by
    intro r₁ r₂ hr
    have hsub_ker : r₁.1 - r₂.1 ∈ K_sub.toSubmodule := by
      show α (r₁.1 - r₂.1) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hr
    have hsub_R : r₁.1 - r₂.1 ∈ R_sub.toSubmodule := R_sub.toSubmodule.sub_mem r₁.2 r₂.2
    have hmem_bot : r₁.1 - r₂.1 ∈ K_sub.toSubmodule ⊓ R_sub.toSubmodule := ⟨hsub_ker, hsub_R⟩
    rw [hcompl_KR.inf_eq_bot, Submodule.mem_bot] at hmem_bot
    exact Subtype.ext (sub_eq_zero.mp hmem_bot)
  have hαR_surj : Function.Surjective αR := by
    rintro ⟨_, ⟨b, rfl⟩⟩
    let eKR := Submodule.prodEquivOfIsCompl K_sub.toSubmodule R_sub.toSubmodule hcompl_KR
    obtain ⟨⟨k, r⟩, hkr⟩ := eKR.surjective b
    change k.1 + r.1 = b at hkr
    refine ⟨r, Subtype.ext ?_⟩
    change α r.1 = α b
    rw [← hkr, map_add]
    have hk0 : α k.1 = 0 := k.2
    rw [hk0, zero_add]
  let eR : R_sub.toSubmodule ≃ₗ[ℂ] I_sub.toSubmodule :=
    LinearEquiv.ofBijective αR ⟨hαR_inj, hαR_surj⟩
  let eB : (K_sub.toSubmodule × R_sub.toSubmodule) ≃ₗ[ℂ] (((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) :=
    Submodule.prodEquivOfIsCompl K_sub.toSubmodule R_sub.toSubmodule hcompl_KR
  let eD : (I_sub.toSubmodule × W.toSubmodule) ≃ₗ[ℂ] ((G ⧸ (H₁ ⊓ H₂)) → ℂ) :=
    Submodule.prodEquivOfIsCompl I_sub.toSubmodule W.toSubmodule hcompl_IW
  let e : ((((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) × W.toSubmodule) ≃ₗ[ℂ]
      (((G ⧸ (H₁ ⊓ H₂)) → ℂ) × ((G ⧸ (H₁ ⊔ H₂)) → ℂ)) :=
    ((eB.symm.prodCongr (LinearEquiv.refl ℂ W.toSubmodule)).trans
      (((eC.symm.prodCongr eR).prodCongr (LinearEquiv.refl ℂ W.toSubmodule)).trans
        ({ toFun := fun p => ((p.1.2, p.2), p.1.1)
           invFun := fun q => ((q.2, q.1.1), q.1.2)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (((G ⧸ (H₁ ⊔ H₂) → ℂ) × I_sub.toSubmodule) × W.toSubmodule) ≃ₗ[ℂ]
            ((I_sub.toSubmodule × W.toSubmodule) × (G ⧸ (H₁ ⊔ H₂) → ℂ))))).trans
      (eD.prodCongr (LinearEquiv.refl ℂ ((G ⧸ (H₁ ⊔ H₂)) → ℂ)))
  have hW_inv : Representation.invariants W.toRepresentation = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    let z₁ : G ⧸ (H₁ ⊓ H₂) := ((1 : G) : G ⧸ (H₁ ⊓ H₂))
    have hconst : ∀ z : G ⧸ (H₁ ⊓ H₂), ψ.1 z = ψ.1 z₁ := by
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      have hfix : ψ.1 (g⁻¹ • ((g : G) : G ⧸ (H₁ ⊓ H₂))) = ψ.1 ((g : G) : G ⧸ (H₁ ⊓ H₂)) :=
        congrFun (congrArg Subtype.val (hψ g)) ((g : G) : G ⧸ (H₁ ⊓ H₂))
      have hsmul : g⁻¹ • ((g : G) : G ⧸ (H₁ ⊓ H₂)) = z₁ := by
        change ((g⁻¹ * g : G) : G ⧸ (H₁ ⊓ H₂)) = ((1 : G) : G ⧸ (H₁ ⊓ H₂))
        rw [inv_mul_cancel]
      rw [hsmul] at hfix
      exact hfix.symm
    have hmem_I : ψ.1 ∈ I_sub.toSubmodule := by
      refine ⟨(fun _ => ψ.1 z₁, 0), ?_⟩
      funext z
      change ψ.1 z₁ - 0 = ψ.1 z
      rw [sub_zero, hconst z]
    have hmem_bot : ψ.1 ∈ I_sub.toSubmodule ⊓ W.toSubmodule := ⟨hmem_I, ψ.2⟩
    rw [hcompl_IW.inf_eq_bot, Submodule.mem_bot] at hmem_bot
    rw [Submodule.mem_bot]
    exact Subtype.ext hmem_bot
  have he_symm_eq : ∀ (g : G)
      (q : ((I_sub.toSubmodule × W.toSubmodule) × (G ⧸ (H₁ ⊔ H₂) → ℂ))),
      e.symm (((eD.prodCongr (LinearEquiv.refl ℂ ((G ⧸ (H₁ ⊔ H₂)) → ℂ))))
        ((((I_sub.toRepresentation.prod W.toRepresentation).prod ρC) g) q)) =
      ((ρB.prod W.toRepresentation) g)
        (e.symm ((eD.prodCongr (LinearEquiv.refl ℂ ((G ⧸ (H₁ ⊔ H₂)) → ℂ))) q)) := by
    intro g q
    rcases q with ⟨⟨i_el, w_el⟩, c_el⟩
    have hsymm_val : ∀ (i₀ : I_sub.toSubmodule) (w₀ : W.toSubmodule) (c₀ : (G ⧸ (H₁ ⊔ H₂)) → ℂ),
        e.symm (eD (i₀, w₀), c₀) = (j c₀ + (eR.symm i₀).1, w₀) := by
      intro i₀ w₀ c₀
      dsimp [e]
      rw [eD.symm_apply_apply]
      rfl
    have heR_eq : ∀ (g₀ : G) (r₀ : R_sub.toSubmodule),
        eR (R_sub.toRepresentation g₀ r₀) = I_sub.toRepresentation g₀ (eR r₀) := by
      intro g₀ r₀
      apply Subtype.ext
      exact hα_eq g₀ r₀.1
    have heR_symm_eq : ∀ (g₀ : G) (i₀ : I_sub.toSubmodule),
        eR.symm (I_sub.toRepresentation g₀ i₀) = R_sub.toRepresentation g₀ (eR.symm i₀) := by
      intro g₀ i₀
      apply eR.injective
      rw [eR.apply_symm_apply, heR_eq, eR.apply_symm_apply]
    change e.symm (eD (I_sub.toRepresentation g i_el, W.toRepresentation g w_el), ρC g c_el) =
      ((ρB.prod W.toRepresentation) g) (e.symm (eD (i_el, w_el), c_el))
    rw [hsymm_val, hsymm_val]
    refine Prod.ext ?_ rfl
    change j (ρC g c_el) + (eR.symm (I_sub.toRepresentation g i_el)).1 =
      ρB g (j c_el + (eR.symm i_el).1)
    rw [map_add, hj_eq, heR_symm_eq]
    rfl
  have he_eq : ∀ (g : G) (u : (((G ⧸ H₁) → ℂ) × ((G ⧸ H₂) → ℂ)) × W.toSubmodule),
      e ((ρB.prod W.toRepresentation) g u) = (ρD.prod ρC) g (e u) := by
    intro g u
    let eDC := eD.prodCongr (LinearEquiv.refl ℂ ((G ⧸ (H₁ ⊔ H₂)) → ℂ))
    let q := eDC.symm (e u)
    have hu : u = e.symm (eDC q) := by
      dsimp [q]
      rw [eDC.apply_symm_apply, e.symm_apply_apply]
    rw [hu, ← he_symm_eq g q, e.apply_symm_apply, e.apply_symm_apply]
    rcases q with ⟨⟨i_el, w_el⟩, c_el⟩
    refine Prod.ext ?_ rfl
    change ρD g i_el.1 + ρD g w_el.1 = ρD g (i_el.1 + w_el.1)
    exact (map_add (ρD g) i_el.1 w_el.1).symm
  exact ⟨W, e, hW_inv, he_eq⟩

/-- Fixing subgroup of an intermediate field `E ≤ L_field` inside `Gal(↥L_field / ℚ)`. -/
private def intermediateSubgroup (L_field E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hEL : E ≤ L_field) : Subgroup (↥L_field ≃ₐ[ℚ] ↥L_field) :=
  let _ : Algebra ↥E ↥L_field := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E ↥L_field :=
    IsScalarTower.of_algebraMap_eq fun q =>
      ((IntermediateField.inclusion hEL).commutes q).symm
  (AlgEquiv.restrictScalarsHom ℚ :
    (↥L_field ≃ₐ[↥E] ↥L_field) →* (↥L_field ≃ₐ[ℚ] ↥L_field)).range

private lemma mem_intermediateSubgroup_iff_fixes
    (L_field E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hEL : E ≤ L_field)
    (g : ↥L_field ≃ₐ[ℚ] ↥L_field) :
    g ∈ intermediateSubgroup L_field E hEL ↔
      ∀ x : ↥L_field, (x : AlgebraicClosure ℚ) ∈ E → g x = x := by
  let _ : Algebra ↥E ↥L_field := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E ↥L_field :=
    IsScalarTower.of_algebraMap_eq fun q =>
      ((IntermediateField.inclusion hEL).commutes q).symm
  change g ∈ (AlgEquiv.restrictScalarsHom ℚ :
      (↥L_field ≃ₐ[↥E] ↥L_field) →* (↥L_field ≃ₐ[ℚ] ↥L_field)).range ↔ _
  constructor
  · rintro ⟨τ, rfl⟩ x hx
    have hinc : IntermediateField.inclusion hEL ⟨(x : AlgebraicClosure ℚ), hx⟩ = x := rfl
    rw [← hinc]
    exact τ.commutes ⟨(x : AlgebraicClosure ℚ), hx⟩
  · intro hfix
    let τ : ↥L_field ≃ₐ[↥E] ↥L_field :=
      { toEquiv := g.toEquiv
        map_mul' := g.map_mul'
        map_add' := g.map_add'
        commutes' := fun y => hfix (IntermediateField.inclusion hEL y) y.2 }
    exact ⟨τ, by ext x; rfl⟩

private lemma hasProd_dedekindZeta_intermediateSubgroup
    (L_field E : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField ↥L_field] [IsGalois ℚ ↥L_field] [NumberField ↥E]
    (hEL : E ≤ L_field)
    (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ)
    (hP : ∀ v, IsEulerFactor
      (cosetPermRep (↥L_field ≃ₐ[ℚ] ↥L_field) (intermediateSubgroup L_field E hEL))
      v (P v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 ℚ) => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (NumberField.dedekindZeta ↥E s) := by
  let _ : Algebra ↥E ↥L_field := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E ↥L_field :=
    IsScalarTower.of_algebraMap_eq fun q =>
      ((IntermediateField.inclusion hEL).commutes q).symm
  exact hasProd_dedekindZeta_tower_cosetPermRep (K := ℚ) (M := ↥E) (L := ↥L_field) P hP hs

private lemma exists_compositum_galois_subgroups
    (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra ℚ L) (_ : IsGalois ℚ L)
      (HK HM : Subgroup (L ≃ₐ[ℚ] L)),
      (∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
        (∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) HK) v (P v)) →
        ∀ {s : ℂ}, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (NumberField.dedekindZeta ↥K s)) ∧
      (∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
        (∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) HM) v (P v)) →
        ∀ {s : ℂ}, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (NumberField.dedekindZeta ↥M s)) ∧
      (∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
        (∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊓ HM)) v (P v)) →
        ∀ {s : ℂ}, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (NumberField.dedekindZeta ↥(K ⊔ M) s)) ∧
      (∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
        (∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊔ HM)) v (P v)) →
        ∀ {s : ℂ}, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (NumberField.dedekindZeta ↥(K ⊓ M) s)) := by
  have : FiniteDimensional ℚ ↥(K ⊔ M) := inferInstance
  have : NumberField ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
    NumberField.of_module_finite ℚ
      ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ))
  have hgal : IsGalois ℚ ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hle_sup :
      K ⊔ M ≤ IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ) :=
    IntermediateField.le_normalClosure (K ⊔ M)
  have hle_K :
      K ≤ IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ) :=
    le_sup_left.trans hle_sup
  have hle_M :
      M ≤ IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ) :=
    le_sup_right.trans hle_sup
  have hle_inf :
      K ⊓ M ≤ IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ) :=
    inf_le_left.trans hle_K
  let HK := intermediateSubgroup
    (IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) K hle_K
  let HM := intermediateSubgroup
    (IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) M hle_M
  let HSup := intermediateSubgroup
    (IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) (K ⊔ M) hle_sup
  let HInf := intermediateSubgroup
    (IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) (K ⊓ M) hle_inf
  have hHSup_eq : HSup = HK ⊓ HM := by
    ext g
    rw [mem_intermediateSubgroup_iff_fixes _ (K ⊔ M) hle_sup g,
      Subgroup.mem_inf,
      mem_intermediateSubgroup_iff_fixes _ K hle_K g,
      mem_intermediateSubgroup_iff_fixes _ M hle_M g]
    constructor
    · intro hsup
      exact ⟨fun x hx => hsup x ((le_sup_left : K ≤ K ⊔ M) hx),
        fun x hx => hsup x ((le_sup_right : M ≤ K ⊔ M) hx)⟩
    · rintro ⟨hK, hM⟩
      let Fg : IntermediateField ℚ (AlgebraicClosure ℚ) :=
        { carrier := {z : AlgebraicClosure ℚ |
            ∃ x : ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)),
              (x : AlgebraicClosure ℚ) = z ∧ g x = x}
          add_mem' := by
            rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
            exact ⟨x + y, rfl, by rw [map_add, hx, hy]⟩
          zero_mem' := ⟨0, rfl, map_zero g⟩
          mul_mem' := by
            rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
            exact ⟨x * y, rfl, by rw [map_mul, hx, hy]⟩
          one_mem' := ⟨1, rfl, map_one g⟩
          inv_mem' := by
            rintro _ ⟨x, rfl, hx⟩
            exact ⟨x⁻¹, rfl, by rw [map_inv₀, hx]⟩
          algebraMap_mem' := fun q => ⟨algebraMap ℚ _ q, rfl, g.commutes q⟩ }
      have hK_le : K ≤ Fg := fun z hz => ⟨⟨z, hle_K hz⟩, rfl, hK ⟨z, hle_K hz⟩ hz⟩
      have hM_le : M ≤ Fg := fun z hz => ⟨⟨z, hle_M hz⟩, rfl, hM ⟨z, hle_M hz⟩ hz⟩
      have hsup_le : K ⊔ M ≤ Fg := sup_le hK_le hM_le
      intro x hx
      rcases hsup_le hx with ⟨x', hx'_eq, hx'_fix⟩
      have hxx' : x = x' := Subtype.ext hx'_eq.symm
      rwa [hxx']
  have hHInf_eq : HInf = HK ⊔ HM := by
    apply le_antisymm
    · intro g hg
      rw [mem_intermediateSubgroup_iff_fixes _ (K ⊓ M) hle_inf g] at hg
      rw [← IntermediateField.fixingSubgroup_fixedField (HK ⊔ HM)]
      rintro ⟨x, hxJ⟩
      have hxK : (x : AlgebraicClosure ℚ) ∈ K := by
        let _ : Algebra ↥K ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          (IntermediateField.inclusion hle_K).toRingHom.toAlgebra
        have : IsScalarTower ℚ ↥K
            ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          IsScalarTower.of_algebraMap_eq fun q =>
            ((IntermediateField.inclusion hle_K).commutes q).symm
        have hgalK : IsGalois ↥K
            ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          IsGalois.tower_top_of_isGalois ℚ ↥K _
        have hfixK : x ∈ IntermediateField.fixedField
            (⊤ : Subgroup (↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) ≃ₐ[↥K]
              ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))) := by
          rintro ⟨τ, -⟩
          have hτ_in_HK : AlgEquiv.restrictScalarsHom ℚ τ ∈ HK := ⟨τ, rfl⟩
          exact hxJ ⟨_, (le_sup_left : HK ≤ HK ⊔ HM) hτ_in_HK⟩
        have htopK : IntermediateField.fixedField
            (⊤ : Subgroup (↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) ≃ₐ[↥K]
              ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))) = ⊥ :=
          ((IsGalois.tfae (F := ↥K)
            (E := ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))).out 1 2).mp
            hgalK
        rw [htopK, IntermediateField.mem_bot] at hfixK
        rcases hfixK with ⟨y, hy⟩
        have hval : (x : AlgebraicClosure ℚ) = (y : AlgebraicClosure ℚ) :=
          congrArg Subtype.val hy.symm
        rw [hval]
        exact y.2
      have hxM : (x : AlgebraicClosure ℚ) ∈ M := by
        let _ : Algebra ↥M ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          (IntermediateField.inclusion hle_M).toRingHom.toAlgebra
        have : IsScalarTower ℚ ↥M
            ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          IsScalarTower.of_algebraMap_eq fun q =>
            ((IntermediateField.inclusion hle_M).commutes q).symm
        have hgalM : IsGalois ↥M
            ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) :=
          IsGalois.tower_top_of_isGalois ℚ ↥M _
        have hfixM : x ∈ IntermediateField.fixedField
            (⊤ : Subgroup (↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) ≃ₐ[↥M]
              ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))) := by
          rintro ⟨τ, -⟩
          have hτ_in_HM : AlgEquiv.restrictScalarsHom ℚ τ ∈ HM := ⟨τ, rfl⟩
          exact hxJ ⟨_, (le_sup_right : HM ≤ HK ⊔ HM) hτ_in_HM⟩
        have htopM : IntermediateField.fixedField
            (⊤ : Subgroup (↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)) ≃ₐ[↥M]
              ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))) = ⊥ :=
          ((IsGalois.tfae (F := ↥M)
            (E := ↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)))).out 1 2).mp
            hgalM
        rw [htopM, IntermediateField.mem_bot] at hfixM
        rcases hfixM with ⟨y, hy⟩
        have hval : (x : AlgebraicClosure ℚ) = (y : AlgebraicClosure ℚ) :=
          congrArg Subtype.val hy.symm
        rw [hval]
        exact y.2
      exact hg x ⟨hxK, hxM⟩
    · refine sup_le ?_ ?_
      · intro g hg
        rw [mem_intermediateSubgroup_iff_fixes _ K hle_K g] at hg
        rw [mem_intermediateSubgroup_iff_fixes _ (K ⊓ M) hle_inf g]
        exact fun x hx => hg x hx.1
      · intro g hg
        rw [mem_intermediateSubgroup_iff_fixes _ M hle_M g] at hg
        rw [mem_intermediateSubgroup_iff_fixes _ (K ⊓ M) hle_inf g]
        exact fun x hx => hg x hx.2
  have hSup_bridge : ∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
      (∀ v, IsEulerFactor (cosetPermRep _ (HK ⊓ HM)) v (P v)) →
      ∀ {s : ℂ}, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (NumberField.dedekindZeta ↥(K ⊔ M) s) := by
    intro P hP s hs
    have hPSup : ∀ v, IsEulerFactor (cosetPermRep _ HSup) v (P v) :=
      hHSup_eq.symm ▸ hP
    exact hasProd_dedekindZeta_intermediateSubgroup _ (K ⊔ M) hle_sup P hPSup hs
  have hInf_bridge : ∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ),
      (∀ v, IsEulerFactor (cosetPermRep _ (HK ⊔ HM)) v (P v)) →
      ∀ {s : ℂ}, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (NumberField.dedekindZeta ↥(K ⊓ M) s) := by
    intro P hP s hs
    have hPInf : ∀ v, IsEulerFactor (cosetPermRep _ HInf) v (P v) :=
      hHInf_eq.symm ▸ hP
    exact hasProd_dedekindZeta_intermediateSubgroup _ (K ⊓ M) hle_inf P hPInf hs
  exact ⟨↥(IntermediateField.normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)),
    inferInstance, inferInstance, inferInstance, hgal, HK, HM,
    fun P hP _ hs => hasProd_dedekindZeta_intermediateSubgroup _ K hle_K P hP hs,
    fun P hP _ hs => hasProd_dedekindZeta_intermediateSubgroup _ M hle_M P hP hs,
    hSup_bridge, hInf_bridge⟩

/-- **Unconditional `ArtinConjecture → DedekindCompositum` reduction**:
under Alpöge's exact `ArtinConjecture`, for all number fields `K, M : IntermediateField ℚ (AlgebraicClosure ℚ)`,
there exists an entire function `g : ℂ → ℂ` such that
`g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s`
for all `1 < s.re`. -/
theorem artinConjecture_implies_dedekindCompositum (hArtin : ArtinConjecture) :
    DedekindCompositum := by
  intro K M _ _ _ _
  obtain ⟨L, _, _, _, _, HK, HM, hBridgeK, hBridgeM, hBridgeSup, hBridgeInf⟩ :=
    exists_compositum_galois_subgroups K M
  obtain ⟨W, eComp, hW_inv, heComp_eq⟩ := compositum_cosetPermRep_split HK HM
  let PW := canonicalEulerFactor W.toRepresentation
  obtain ⟨g, hg_diff, hg_prod⟩ :=
    artinConjecture_entire_of_invariants_eq_bot hArtin
      (Module.finrank ℂ W.toSubmodule) ℚ L W.toSubmodule rfl
      W.toRepresentation hW_inv PW (canonicalEulerFactor_spec _)
  let PK := canonicalEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) HK)
  let PM := canonicalEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) HM)
  let PSup := canonicalEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊓ HM))
  let PInf := canonicalEulerFactor (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊔ HM))
  have hP_balance : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℂ),
      (PK v z * PM v z) * PW v z = PSup v z * PInf v z := by
    intro v z
    have hB_ef :
        IsEulerFactor ((cosetPermRep (L ≃ₐ[ℚ] L) HK).prod (cosetPermRep (L ≃ₐ[ℚ] L) HM)) v
          (fun w => PK v w * PM v w) :=
      isEulerFactor_prod _ _ v (canonicalEulerFactor_spec _ v) (canonicalEulerFactor_spec _ v)
    have hBW_ef : IsEulerFactor
        (((cosetPermRep (L ≃ₐ[ℚ] L) HK).prod (cosetPermRep (L ≃ₐ[ℚ] L) HM)).prod
          W.toRepresentation) v
        (fun w => (PK v w * PM v w) * PW v w) :=
      isEulerFactor_prod _ _ v hB_ef (canonicalEulerFactor_spec _ v)
    have hDC_from_e : IsEulerFactor
        ((cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊓ HM)).prod (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊔ HM))) v
        (fun w => (PK v w * PM v w) * PW v w) :=
      isEulerFactor_congr_equiv _ _ eComp heComp_eq v hBW_ef
    have hDC_direct : IsEulerFactor
        ((cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊓ HM)).prod (cosetPermRep (L ≃ₐ[ℚ] L) (HK ⊔ HM))) v
        (fun w => PSup v w * PInf v w) :=
      isEulerFactor_prod _ _ v (canonicalEulerFactor_spec _ v) (canonicalEulerFactor_spec _ v)
    exact congrFun (isEulerFactor_unique _ v hDC_from_e hDC_direct) z
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  have hzeta_K := hBridgeK PK (canonicalEulerFactor_spec _) hs
  have hzeta_M := hBridgeM PM (canonicalEulerFactor_spec _) hs
  have hzeta_Sup := hBridgeSup PSup (canonicalEulerFactor_spec _) hs
  have hzeta_Inf := hBridgeInf PInf (canonicalEulerFactor_spec _) hs
  have hLHS := (hg_prod s hs).mul (hzeta_K.mul hzeta_M)
  have hRHS := hzeta_Sup.mul hzeta_Inf
  have hLHS' : HasProd
      (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (PSup v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
          (PInf v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (g s * (NumberField.dedekindZeta ↥K s * NumberField.dedekindZeta ↥M s)) := by
    have hfun :
        (fun v : HeightOneSpectrum (𝓞 ℚ) =>
          (PSup v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            (PInf v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
        (fun v : HeightOneSpectrum (𝓞 ℚ) =>
          (PW v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            ((PK v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
              (PM v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)) := by
      funext v
      set z := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
      rw [← mul_inv (PSup v z) (PInf v z), ← hP_balance v z,
        mul_inv (PK v z * PM v z) (PW v z), mul_inv (PK v z) (PM v z),
        mul_comm ((PK v z)⁻¹ * (PM v z)⁻¹) (PW v z)⁻¹]
    rwa [hfun]
  exact hLHS'.unique hRHS

/-- **Full unconditional `ArtinConjecture → DedekindConjecture` theorem**
(`ArtinHolomorphy.Statement → DedekindConjecture.Statement` on Alpöge's exact 7 December 2026 Lean
definitions, with zero extra hypotheses). -/
theorem artinConjecture_implies_dedekindConjecture :
    ArtinConjecture → DedekindConjectureStatement :=
  fun hArtin =>
    ⟨artinConjecture_implies_dedekindQuotient hArtin,
     artinConjecture_implies_dedekindCompositum hArtin⟩

end UnconditionalArtinToDedekind

end

end TruthMines.ArtinSubfieldWeilContinuation
