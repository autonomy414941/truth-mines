module

public import TruthMines.Results.RecoveringSets.Outputs

/-!
# Two complementary projections from one member

Fix x. The projection to x gives the intersection with x, and
the projection to its complement determines the union with x.
Both are injective away from x. At least one is fully injective
since no three distinct members can lie on a chain.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω I : Type} [Fintype Ω] [Fintype I]

private theorem flag (p : Law Ω) (f : Ω → Finset I) (x : Ω)
    (hf : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) :
    p.entropy ≤ p.info f + log 2 := by
  let g (a : Ω) := decide (a = x)
  have he : Function.Injective (Law.join f g) := by
    intro a b hab
    simp only [Law.join,g,Prod.mk.injEq,decide_eq_decide] at hab
    by_cases h : a = x
    · exact h.trans (hab.2.mp h).symm
    exact hf a b h (fun hb ↦ h (hab.2.mpr hb)) hab.1
  have hh := p.subadd f g
  rw [p.info_injective _ he] at hh
  have hu := info_card p g
  norm_num at hu
  linarith only [hh,hu]

omit [Fintype Ω] [Fintype I] in
private theorem full {f : Ω → Finset I} {x : Ω}
    (hf : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (hs : ∀ a, a ≠ x → f a ≠ f x) : Function.Injective f := by
  intro a b he
  by_cases ha : a = x
  · subst a
    exact by_contra fun hn ↦ hs b (Ne.symm hn) he.symm
  by_cases hb : b = x
  · subst b
    exact False.elim (hs a ha he)
  exact hf a b ha hb he

theorem complementary (p : Law Ω) (X : Ω → Finset I) (hi : Function.Injective X)
    (hu : UniquePairs (unions X)) (hm : UniquePairs (meets X)) (x : Ω) :
    2*p.entropy - log 2 ≤
      p.info (Law.proj X (X x)) + p.info (Law.proj X (X x)ᶜ) := by
  let f := Law.proj X (X x)
  let g := Law.proj X (X x)ᶜ
  have hj (a b : Ω) (h : g a = g b) : unions X (a,x) = unions X (b,x) := by
    ext i
    by_cases hix : i ∈ X x
    · simp [unions,hix]
    simpa [g,Law.proj,unions,hix] using Finset.ext_iff.mp h i
  have hf (a b : Ω) (ha : a ≠ x) (hb : b ≠ x) (h : f a = f b) : a = b :=
    (hm a x b x ha hb h).elim And.left fun he ↦ (ha he.1).elim
  have hg (a b : Ω) (ha : a ≠ x) (hb : b ≠ x) (h : g a = g b) : a = b :=
    (hu a x b x ha hb (hj a b h)).elim And.left fun he ↦ (ha he.1).elim
  change _ ≤ p.info f + p.info g
  by_cases hs : ∀ a, a ≠ x → f a ≠ f x
  · rw [p.info_injective _ (full hf hs)]
    linarith only [flag p g x hg]
  push Not at hs
  obtain ⟨a,ha,he⟩ := hs
  have hxa : X x ⊆ X a := by
    apply inter_eq_right.mp
    simpa [f,Law.proj] using he
  have hs' (b : Ω) (hb : b ≠ x) (ht : g b = g x) : False := by
    have hbx : X b ⊆ X x := by simpa [unions] using hj b x ht
    have hba : b ≠ a := fun e ↦ hb (hi (Subset.antisymm hbx (e.symm ▸ hxa)))
    have hd : meets X (b,x) = meets X (b,a) := by
      exact (inter_eq_left.mpr hbx).trans (inter_eq_left.mpr (hbx.trans hxa)).symm
    rcases hm b x b a hb hba hd with h|h
    · exact ha h.2.symm
    exact hba h.1
  rw [p.info_injective _ (full hg hs')]
  linarith only [flag p f x hf]


end TruthMines.RecoveringSets
