module

public import TruthMines.Results.CyclotomicLehmer.Transfer
public import TruthMines.Core.NumberTheory.Arith.Local.CycloBasis

/-!
# The two congruences on coefficients

Over the base, the inverse geometric Frobenius works modulo p.
On the ramified part, use the integral power basis at a primitive
root of unity and the exact size of a cyclotomic difference.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Local IntermediateField
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

lemma frob_match (σ : Place p) {θ : Aut} {g : GQp p.val} (hg : IsGeoFrob g p.val)
    (hθ : ∀ (σ : Place p) (a : A), a ∈ base p → σ (θ a) = g⁻¹ (σ a)) (r : ℕ) :
    Match (base p) σ (σ.comp (θ^r).toRingHom) r (1/(p.val:ℝ)) := by
  let τ := σ.comp (θ^r).toRingHom
  have he (a) (ha : a ∈ base p) : τ a = (g^r)⁻¹ (σ a) := by
    change σ ((θ^r) a) = _
    induction r generalizing σ with
    | zero => simp
    | succ r ih =>
      rw [pow_succ' θ,AlgEquiv.mul_apply,pow_succ' g,mul_inv_rev,AlgEquiv.mul_apply]
      exact (ih (σ.comp θ.toRingHom)).trans (by
        change (g^r)⁻¹ (σ (θ a)) = _
        rw [hθ _ _ ha])
  refine ⟨le_rfl,fun a ha ↦ (congrArg norm (he a ha)).trans (norm_gqp_apply _ _),?_⟩
  intro a ha h
  have hu := (unram p.val).sub_mem (base_unram τ ha)
    (pow_mem (base_unram σ ha) (p.val^r))
  have hl : ‖τ a - (σ a)^(p.val^r)‖ < 1 := by
    rw [he _ ha]
    exact (hg.pow r).inv_apply _ h
  have hh := norm_le_zpow_of_mem_unram hu (-1) (by simpa using hl)
  simpa only [zpow_neg_one,one_div] using hh

private lemma in_extension (σ : Place p) {a ζ : A} {t : ℕ} (hζ : IsPrimitiveRoot ζ (p.val^t))
    (ha : a ∈ level p t) : σ a ∈ (unram p.val)⟮σ ζ⟯ := by
  have h : base p ≤ (unram p.val)⟮σ ζ⟯.toSubfield.comap σ := by
    intro b hb
    exact (unram p.val)⟮σ ζ⟯.algebraMap_mem ⟨σ b,base_unram σ hb⟩
  exact level_le h hζ (mem_adjoin_simple_self _ _) ha

private lemma inertia_bound {t m : ℕ} {ζ η : Qpbar p.val} (hζ : IsPrimitiveRoot ζ (p.val^(t+1)))
    (hη : IsPrimitiveRoot η (p.val^(m+1))) {g : GQp p.val} (hg : g ∈ inertia p.val)
    (he : (g ζ)^(p.val^(m+1)) = ζ^(p.val^(m+1)))
    {a : Qpbar p.val} (ha : a ∈ (unram p.val)⟮ζ⟯) (ha' : ‖a‖ ≤ 1) :
    ‖g a - a‖ ≤ ‖η - 1‖ := by
  have hd := unramNorm_unram p.val
  have hp := norm_p p.val (unram p.val)
  obtain ⟨f,hf,rfl⟩ := hζ.ultra_exists_aeval hp hd a ha
  have hb := hζ.ultra_norm_coeff_le_one hp hd f hf ha'
  rw [aeval_def,eval₂_eq_sum,Polynomial.sum,map_sum,← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  have hfix (b : unram p.val) : g (algebraMap (unram p.val) (Qpbar p.val) b) =
      algebraMap (unram p.val) (Qpbar p.val) b := (mem_unram p.val).mp b.property _ hg
  rw [map_mul,hfix,map_pow,← mul_sub,norm_mul,norm_algebraMap']
  apply (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans
  have hn := hζ.ne_zero (pow_pos p.property.pos _).ne'
  have he' : ((g ζ)^i / ζ^i)^(p.val^(m+1)) = 1 := by
    rw [div_pow,pow_right_comm (g ζ),pow_right_comm ζ,he,div_self (by positivity)]
  have H := hη.ultra_sub_one_le he'
  rwa [div_sub_one (pow_ne_zero i hn),norm_div,norm_pow,
    hζ.norm_is_one (pow_pos p.property.pos _).ne',one_pow,div_one] at H


/-- If two embeddings agree below the last m steps, the coefficient
error is at most the distance of a primitive p^m-th root from one. -/
lemma inertia_match {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (σ τ : Place p)
    (h : ∀ a ∈ base p, σ a = τ a)
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p.val^t)) (he : (τ ζ)^(p.val^m) = (σ ζ)^(p.val^m)) :
    ∃ u : ℝ, Match (level p t) σ τ 0 u ∧ u ≤ 1 ∧ u^(p.val^m) ≤ 1/(p.val:ℝ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Qpbar p.val) (p.val^(m+1))
  have hu : ‖η-1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine ((PadicAlgCl.isNonarchimedean p.val) _ _).trans ?_
    rw [norm_neg,norm_one,hη.norm_is_one (pow_pos p.property.pos _).ne',max_self]
  have hu' := hη.ultra_norm_sub_one_pow
  rw [norm_prime] at hu'
  have hu0 : 1/(p.val:ℝ) ≤ ‖η-1‖ := hu'.symm.le.trans (pow_le_of_le_one
    (norm_nonneg _) hu (Nat.totient_pos.mpr (pow_pos p.property.pos _)).ne')
  obtain ⟨g,hg,hg'⟩ := local_inertia σ τ h hζ
  rw [hg' _ (root_mem_level hζ.pow_eq_one)] at he
  refine ⟨‖η-1‖,⟨hu0,fun a ha ↦ by rw [hg' a ha,norm_gqp_apply],?_⟩,hu,?_⟩
  · intro a ha ha'
    rw [hg' _ ha,pow_zero,pow_one]
    exact inertia_bound (hζ.map_of_injective σ.injective) hη hg he (in_extension σ hζ ha) ha'
  · exact (pow_le_pow_of_le_one (norm_nonneg _) hu (Nat.totient_le _)).trans_eq hu'

end TruthMines.Results.CyclotomicLehmer
