module

public import TruthMines.Results.ProjectiveSplitting.Twist
public import TruthMines.Results.ThreeAdic.Quartic

/-!
# The twisted fiber avoids all Frobenius fixed points

At a fixed point, the equation would force a square root of e
among the (p-1)st roots of unity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {e b c x : A}

/-- The nonarchimedean requirements, shared by the binary and odd cases. -/
structure Coeff (p : Nat.Primes) (e c : A) : Prop where
  localData : ∀ σ : A →+* PadicAlgCl p.val, ∃ d u : ℤ_[p.val],
    includeInt p.val d = σ e ∧ includeInt p.val u = σ c ∧ PadicInt.toZMod u ≠ 0
  finite : ∀ v : Emb A, v.base ≠ none → v.abv e ≤ 1 ∧ v.abv c ≤ 1

lemma Twist.coeff (h : Twist p e) (hb : Input p b) (he : c^2 = e*b) : Coeff p e c where
  localData := h.coefficients hb he
  finite v hv := by
    have hu : v.abv c ^ 2 ≤ 1 := by rw [← map_pow,he,map_mul,h.size,one_mul]; exact hb.finite v hv
    exact ⟨(h.size v).le,by nlinarith⟩

theorem Coeff.describe (h : Coeff p e c)
    (σ : A →+* PadicAlgCl p.val) :
    #(rootsIn p.val e c) = p.val+1 ∧
    (∀ x ∈ rootsIn p.val e c, σ x ∈ (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).fieldRange) ∧
    ∃ z ∈ rootsIn p.val e c, 1 < ‖σ z‖ ∧ ∀ x ∈ rootsIn p.val e c, x ≠ z → ‖σ x‖ ≤ 1 := by
  obtain ⟨a,t,ha,hc,hc'⟩ := h.localData σ
  have H := split a t hc'
  dsimp only at H
  rw [ha,hc,← image_rootsIn,card_image_of_injective _ σ.injective] at H
  obtain ⟨hcard,hs,z,hz,hz1,hu⟩ := H
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  exact ⟨hcard,fun x hx ↦ hs _ (mem_image_of_mem σ hx),t,ht,hz1,
    fun x hx hne ↦ hu _ (mem_image_of_mem σ hx) (σ.injective.ne hne)⟩

lemma Coeff.card (h : Coeff p e c) : #(rootsIn p.val e c) = p.val+1 := by
  obtain ⟨⟨q,σ⟩,hq⟩ := Emb.base_surjective (L := A) (some p)
  change q = some p at hq
  subst q
  exact (h.describe σ).1

lemma Coeff.totally (h : Coeff p e c) (hx : x ∈ rootsIn p.val e c) :
    x ∈ totallyPadic p :=
  mem_totallyPadic.mpr fun σ ↦ (h.describe σ).2.1 x hx

lemma Twist.no_fixed (h : Twist p e) (hx : x ∈ rootsIn p.val e c) : x^p.val ≠ x := by
  intro he
  have H := mem_rootsIn.mp hx
  have hp0 : (p.val : A) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hs : x^2 = e := by
    simpa [equation,pow_succ,he,hp0,sub_eq_zero,sq] using H
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h.ne (by simpa using hs.symm)
  have he' : x^(p.val-1) = 1 :=
    mul_left_cancel₀ hx0 (by rw [← pow_succ',Nat.sub_add_cancel p.property.pos,he,mul_one])
  have H' : e^(p.val/2) = 1 := by rwa [← hs,← pow_mul,h.twice]
  rw [h.half] at H'
  norm_num at H'

lemma Twist.nt (h : Twist p e) (hc : Coeff p e c) (hx : x ∈ rootsIn p.val e c) :
    Nontorsion x := by
  let a : totallyPadic p := ⟨x,hc.totally hx⟩
  have hd : relativeDegree p x = 1 := by
    change (minpoly (totallyPadic p) (algebraMap (totallyPadic p) A a)).natDegree = 1
    rw [minpoly.eq_X_sub_C,Polynomial.natDegree_X_sub_C]
  have hn : x^p.val ∉ conjugates p x := by
    intro hy
    have := IsGalois.tower_top_of_isGalois ℚ (totallyPadic p) A
    obtain ⟨σ,hσ⟩ := (mem_conjugates.mp hy).symm.exists_algEquiv
    exact h.no_fixed hx (hσ.symm.trans (σ.commutes a))
  have hl := relative_lower p hn
  rw [hd, Nat.cast_one,one_mul] at hl
  have hp := h.large
  have hh := log_lt_log (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast (show 2 < p.val by omega) : (2:ℝ) < p.val)
  apply ThreeAdic.nontorsion_of_height
  · intro he
    exact h.no_fixed hx (by rw [he,zero_pow p.property.ne_zero])
  · apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (p.val : ℝ) + 1)
    linarith

end TruthMines.Results.ProjectiveSplitting
