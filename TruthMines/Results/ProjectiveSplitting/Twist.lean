module

public import TruthMines.Results.ProjectiveSplitting.Split
public import TruthMines.Results.ProjectiveSplitting.Quadratic
public import TruthMines.Results.Fili.Annulus
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A cyclotomic twist and a totally positive parameter

Take a primitive (p-1)st root e and a totally positive integer b with
all its p-adic conjugates reducing to nonsquares. The two nonsquare
classes cancel, so both solutions of c² = e b lie in the totally
p-adic field and are units at p.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic
open scoped Classical
attribute [local instance] primes_fact

structure Input (p : Nat.Primes) (b : A) : Prop where
  localData : ∀ σ : A →+* PadicAlgCl p.val, ∃ t : ℤ_[p.val],
    includeInt p.val t = σ b ∧ PadicInt.toZMod t ^ (p.val/2) = -1
  finite : ∀ v : Emb A, v.base ≠ none → v.abv b ≤ 1
  arch : ∀ σ : A →+* ℂ, ∃ r : ℝ, σ b = (r : ℂ) ∧ 0 < r ∧ r < (p.val : ℝ)^2

structure Twist (p : Nat.Primes) (e : A) : Prop where
  large : 5 ≤ p.val
  prim : IsPrimitiveRoot e (p.val-1)

variable {p : Nat.Primes} {e b c : A}

lemma twist_exists (hp : 5 ≤ p.val) : ∃ e, Twist p e := by
  let : NeZero ((p.val-1 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨e,he⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val-1)
  exact ⟨e,hp,he⟩

lemma Twist.twice (h : Twist p e) : 2*(p.val/2) = p.val-1 := by
  have hp := h.large
  obtain ⟨k,hk⟩ := p.property.odd_of_ne_two (by omega)
  omega

lemma Twist.size (h : Twist p e) (v : Emb A) : v.abv e = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (Nat.sub_pos_of_lt p.property.one_lt).ne',
    ← map_pow, h.prim.pow_eq_one, map_one]

lemma Twist.ne (h : Twist p e) : e ≠ 0 :=
  h.prim.ne_zero (Nat.sub_pos_of_lt p.property.one_lt).ne'

lemma Twist.half (h : Twist p e) : e^(p.val/2) = -1 := by
  have hp := h.large
  have hs : (e^(p.val/2))^2 = 1 := by rw [← pow_mul,mul_comm,h.twice,h.prim.pow_eq_one]
  exact (sq_eq_one_iff.mp hs).resolve_left (h.prim.pow_ne_one_of_pos_of_lt (by omega) (by omega))

lemma Twist.local (h : Twist p e) (σ : A →+* PadicAlgCl p.val) :
    ∃ a : ℤ_[p.val], includeInt p.val a = σ e ∧ PadicInt.toZMod a ^ (p.val/2) = -1 := by
  obtain ⟨a,ha⟩ := Fili.unit_split (p := p.val) 0 (z := σ e) (by
    simp [← map_pow, h.prim.pow_eq_one])
  have he : a^(p.val/2) = -1 := by
    apply PadicInt.coe_inj.mp
    apply (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).injective
    change includeInt p.val (a^(p.val/2)) = includeInt p.val (-1)
    rw [map_pow,ha,← map_pow,h.half,map_neg,map_one,map_neg,map_one]
  exact ⟨a,ha,by rw [← map_pow,he,map_neg,map_one]⟩

lemma Twist.coefficients (h : Twist p e) (hb : Input p b) (he : c^2 = e*b)
    (σ : A →+* PadicAlgCl p.val) :
    ∃ a t : ℤ_[p.val], includeInt p.val a = σ e ∧ includeInt p.val t = σ c ∧
      PadicInt.toZMod t ≠ 0 := by
  obtain ⟨a,ha,ha'⟩ := h.local σ
  obtain ⟨u,hu,hu'⟩ := hb.localData σ
  obtain ⟨t,ht,ht'⟩ := split_product h.large ha' hu' (z := σ c)
    (by rw [ha,hu,← map_pow,he,map_mul])
  exact ⟨a,t,ha,ht,ht'⟩

end TruthMines.Results.ProjectiveSplitting
