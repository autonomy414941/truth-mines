module

public import TruthMines.Results.ProjectiveSplitting.Inverse

/-!
# Infinitely many totally positive parameters

Choose one preimage per input. The resulting injection on the parameter
set misses m, whose forward image is zero.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {m n : ℕ}

private lemma Centers.start (h : Centers p m n) : Input p m where
  localData σ := ⟨m,by rw [map_natCast,map_natCast],by rw [map_natCast,h.firstClass]⟩
  finite v hv := (Emb.isIntegral_iff _).mp (isIntegral_natCast _) v hv
  arch σ := ⟨m,by rw [map_natCast,Complex.ofReal_natCast],h.first.lower,h.first.upper⟩

private lemma Input.ne {b : A} (hb : Input p b) : b ≠ 0 := by
  obtain ⟨⟨q,σ⟩,hq⟩ := Emb.base_surjective (L := A) none
  change q = none at hq
  subst q
  obtain ⟨r,hr,hr0,_⟩ := hb.arch σ
  intro he
  rw [he,map_zero] at hr
  exact Complex.ofReal_ne_zero.mpr hr0.ne' hr.symm

private lemma preimage (p : Nat.Primes) (m n : ℕ) (b : A) :
    ∃ z : A, (z-m)*(z-n) = p.val*b := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (((m:A)-n)^2+4*p.val*b) (by decide : 0 < 2)
  exact ⟨(m+n+s)/2,by linear_combination hs/4⟩

theorem Centers.infinite (h : Centers p m n) : {b : A | Input p b}.Infinite := by
  let S := {b : A | Input p b}
  have hpre (b : S) : ∃ z : S, ((z : A)-m)*((z : A)-n) = p.val*(b : A) := by
    obtain ⟨z,hz⟩ := preimage p m n b
    exact ⟨⟨z,h.back b.property hz⟩,hz⟩
  choose f hf using hpre
  have hp : (p.val : A) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hi : Function.Injective f := by
    intro b c he
    have H := hf b
    rw [he,hf c] at H
    exact Subtype.ext (mul_left_cancel₀ hp H.symm)
  intro hfin
  have : Fintype S := hfin.fintype
  let a : S := ⟨m,h.start⟩
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi a
  have H := hf b
  rw [hb] at H
  have hn := mul_ne_zero hp (Input.ne (p := p) (b := b) b.property)
  exact hn (by simpa [a] using H.symm)

end TruthMines.Results.ProjectiveSplitting
