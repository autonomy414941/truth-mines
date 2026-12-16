module

public import TruthMines.ProjectiveSplitting.Fiber
public import TruthMines.Fili.Heights

/-!
# Height sum on projectively split fibers

At p only one root can contribute, and it contributes at most log p.
At every other finite prime all roots are integral.
-/

@[expose] public noncomputable section

namespace TruthMines.ProjectiveSplitting

open Core.NumberTheory.Arith Emb TotallyPadic Fili Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {e c x : A}

private lemma Coeff.large_root (h : Coeff p e c) (hx : x ∈ rootsIn p.val e c)
    {v : Emb A} (hv : v.base ≠ none) (hl : 1 < v.abv x) :
    v.abv (p.val : A) * v.abv x ≤ 1 := by
  obtain ⟨he,hc⟩ := h.finite v hv
  have hp := p.property.one_lt
  have h1 := v.isNonarchimedean hv (x^p.val) (-x)
  have hl' : v.abv x ≤ v.abv x^p.val := by
    simpa only [pow_one] using (pow_le_pow_right₀ hl.le hp.le)
  rw [← sub_eq_add_neg, map_pow, v.abv.map_neg, max_eq_left hl'] at h1
  have h2 := v.isNonarchimedean hv (x^(p.val+1)-e) e
  rw [sub_add_cancel, map_pow] at h2
  have h3 := (le_max_iff.mp h2).resolve_right (not_le_of_gt
    (he.trans_lt (one_lt_pow₀ hl (Nat.succ_ne_zero _))))
  have H := mem_rootsIn.mp hx
  rw [equation,one_mul,add_eq_zero_iff_eq_neg] at H
  have heq := congrArg v.abv H
  rw [map_mul,v.abv.map_neg,map_mul] at heq
  have hi := (mul_le_mul_of_nonneg_left h3 (v.abv.nonneg (p.val:A))).trans
    (heq.le.trans ((mul_le_of_le_one_left (v.abv.nonneg _) hc).trans h1))
  rwa [pow_succ',← mul_assoc,mul_le_iff_le_one_left (pow_pos (zero_lt_one.trans hl) _)] at hi

lemma low {v : Emb A} (h : v.abv x ≤ 1) : localHeight x v = 0 :=
  le_antisymm (v.logsAff_le le_rfl (fun _ ↦ h.trans_eq exp_zero.symm))
    (v.logsAff_nonneg Set.finite_range_const)

private lemma Coeff.finite_sum (h : Coeff p e c) {v : Emb A} (hv : v.base ≠ none) :
    log (v.abv (p.val:A)) + ∑ x ∈ rootsIn p.val e c, localHeight x v ≤ 0 := by
  obtain ⟨_|q,σ⟩ := v
  · exact (hv rfl).elim
  by_cases hq : q = p
  · subst q
    obtain ⟨z,hz,hz',hu⟩ := (h.describe σ).2.2
    rw [sum_eq_single_of_mem z hz (fun x hx hne ↦ low (hu x hx hne)),local_high hz'.le]
    have hn := (Emb.mk (some p) σ).abv.pos
      (show (p.val:A) ≠ 0 from Nat.cast_ne_zero.mpr p.property.ne_zero)
    have hz0 : 0 < (Emb.mk (some p) σ).abv z := zero_lt_one.trans hz'
    rw [← log_mul hn.ne' hz0.ne']
    exact log_nonpos (mul_nonneg hn.le hz0.le) (h.large_root hz hv hz')
  · have hs : (Emb.mk (some q) σ).abv (p.val:A) = 1 := by
      change ‖σ (p.val:A)‖ = 1
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[q.val] (PadicAlgCl q.val)),
        norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.coprime_primes q.property p.property]
      exact fun he ↦ hq (Subtype.ext he)
    rw [hs,log_one,zero_add]
    refine le_of_eq (sum_eq_zero fun x hx ↦ low ?_)
    by_contra! hlt
    have H := h.large_root hx hv hlt
    rw [hs, one_mul] at H
    exact hlt.not_ge H

theorem Coeff.height_sum (h : Coeff p e c) {B : ℝ}
    (ha : ∀ σ : A →+* ℂ, ∑ x ∈ rootsIn p.val e c, localHeight x ⟨none,σ⟩ ≤ B) :
    ∑ x ∈ rootsIn p.val e c, height x ≤ log p.val + B := by
  have hs : light (fun v ↦ ∑ x ∈ rootsIn p.val e c, localHeight x v) :=
    light_sum fun _ _ ↦ light_logsAff Set.finite_range_const
  have H := mean_mono ((light_log (p.val:A)).add hs) (light_arch (log p.val+B))
  suffices hi : ∀ v : Emb A, log (v.abv (p.val:A)) +
      ∑ x ∈ rootsIn p.val e c, localHeight x v ≤ v.arch (log p.val+B) by
    simpa only [mean_add, product_formula, zero_add, mean_arch, mean_sum, mean_local] using H hi
  intro v
  by_cases hv : v.base = none
  · rw [abv_prime p hv,arch,ite_eq_left hv]
    obtain ⟨q,σ⟩ := v
    change q = none at hv
    subst q
    exact add_le_add le_rfl (ha σ)
  · rw [arch,ite_eq_right hv]
    exact h.finite_sum hv

end TruthMines.ProjectiveSplitting
