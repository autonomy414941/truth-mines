module

public import TruthMines.Results.MultisectionRigidity.Statement
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ring

namespace TruthMines.Results.MultisectionRigidity

open PowerSeries

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {R : Subalgebra k L} {S : Subalgebra k K} {d e : L} {f g : K →ₐ[k] L}
  {B : Subalgebra k K⟦X⟧}

public lemma special_iff {x : K} : x ∈ special B ↔ ∃ b ∈ B, constantCoeff b = x :=
  Subalgebra.mem_map

/-- The difference on the chosen function generates the contact ideal. -/
@[expose] public def Separates (R : Subalgebra k L) (d e : L) : Prop :=
  ∃ u : R, IsUnit u ∧ e = d * (u : L)

private lemma Separates.factor (h : Separates R d e) : ∃ v ∈ R, d = v * e := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨v, v.property, ?_⟩
  have eq : (v : L) * (u : L) = 1 := congrArg Subtype.val hv
  rw [mul_left_comm, eq, mul_one]

public lemma Separates.integral {z : L} (h : Separates R d e)
    (hz : IsIntegral R (e * z)) : IsIntegral R (d * z) := by
  obtain ⟨v, hv, he⟩ := h.factor
  have hi : IsIntegral R v := isIntegral_algebraMap (R := R) (x := ⟨v, hv⟩)
  rw [he, mul_assoc]
  exact hi.mul hz

/-- An element of pole order at most one along a reduced principal divisor
has no pole if its square also has pole order at most one. -/
public lemma Separates.clear (h : Separates R d e) (hc : SimpleContact R S f g d)
    (z : L) (hz : e * z ∈ R) (hz2 : e * z ^ 2 ∈ R) : z ∈ R := by
  obtain ⟨v, hv, he⟩ := h.factor
  have h1 : d * z ∈ R := by rw [he, mul_assoc]; exact R.mul_mem hv hz
  have h2 : d * z ^ 2 ∈ R := by rw [he, mul_assoc]; exact R.mul_mem hv hz2
  let x : R := ⟨d * z, h1⟩
  obtain ⟨t, ht, hr⟩ := hc.2.2.2.2
  have hx : x ∈ Ideal.span {t} := by
    apply hr
    refine ⟨2, Ideal.mem_span_singleton.mpr ⟨⟨d * z ^ 2, h2⟩, ?_⟩⟩
    apply Subtype.ext
    change (d * z) ^ 2 = (t : L) * (d * z ^ 2)
    rw [ht]
    ring
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hx
  have eq : d * z = (t : L) * (w : L) := congrArg Subtype.val hw
  rw [ht] at eq
  rw [mul_left_cancel₀ hc.2.1 eq]
  exact w.property

/-- A function poorly separating the maps is a difference of two separating
functions. This works also away from the contact divisor. -/
public lemma SimpleContact.test (h : SimpleContact R (special B) f g d)
    {P : K⟦X⟧ → Prop} (sub : ∀ a b, P a → P b → P (a - b))
    (ok : ∀ b ∈ B, Separates R d (g (constantCoeff b) - f (constantCoeff b)) → P b) :
    ∀ b ∈ B, P b := by
  intro b hb
  let _ : IsLocalRing R := h.1
  obtain ⟨u, hu, hu'⟩ := (h.2.2.1 _ (special_iff.mpr ⟨b, hb, rfl⟩)).2.2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨u, hu⟩ : R) with h₁ | h₂
  · exact ok b hb ⟨⟨u, hu⟩, h₁, hu'⟩
  · obtain ⟨x, hx, hd⟩ := h.2.2.2.1
    obtain ⟨a, ha, rfl⟩ := special_iff.mp hx
    have pa : P a := ok a ha ⟨1, isUnit_one, by simpa using hd⟩
    have pb : P (a - b) := by
      refine ok _ (B.sub_mem ha hb) ⟨1 - (⟨u, hu⟩ : R), h₂, ?_⟩
      rw [map_sub, map_sub, map_sub, sub_sub_sub_comm, hd, hu']
      change d - d * u = d * (1 - u)
      ring
    simpa only [sub_sub_cancel] using sub a (a - b) pa pb

end TruthMines.Results.MultisectionRigidity
