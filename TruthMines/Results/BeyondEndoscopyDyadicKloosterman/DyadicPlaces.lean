-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicConicIntegral
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-! Transfer the simple-root lifting property along the canonical comparison
of the two completions; keep the exact integer ring in the statement. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

private theorem henselian_of_equiv {A B:Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [HenselianLocalRing B](e:A≃+*B):HenselianLocalRing A:=by
  constructor
  intro f hf a h₀ h'
  have U(x:A):IsUnit (e x)↔IsUnit x:=
    ⟨fun h=>by
      have H:=h.map e.symm.toRingHom
      change IsUnit (e.symm (e x)) at H
      rwa [e.symm_apply_apply] at H,
      fun h=>h.map e.toRingHom⟩
  have hB:(f.map e.toRingHom).eval (e a)∈maximalIdeal B:=by
    change (f.map e.toRingHom).eval (e.toRingHom a)∈maximalIdeal B
    rw [eval_map_apply,mem_maximalIdeal,mem_nonunits_iff]
    exact fun h=>(mem_maximalIdeal _).1 h₀ ((U _).1 h)
  have hD:IsUnit ((f.map e.toRingHom).derivative.eval (e a)):=by
    change IsUnit ((f.map e.toRingHom).derivative.eval (e.toRingHom a))
    rw [derivative_map,eval_map_apply]
    exact h'.map e.toRingHom
  obtain ⟨b,hb,hba⟩:=HenselianLocalRing.is_henselian _ (hf.map _) (e a) hB hD
  refine ⟨e.symm b,?_,?_⟩
  · change f.eval (e.symm b)=0
    apply e.injective
    have eq:=Polynomial.eval_map_apply (p:=f) e.toRingHom (e.symm b)
    change (f.map e.toRingHom).eval (e (e.symm b))=e (f.eval (e.symm b)) at eq
    rw [e.apply_symm_apply] at eq
    rw [←eq,map_zero]
    exact hb
  · rw [mem_maximalIdeal,mem_nonunits_iff,←U]
    rw [map_sub,e.apply_symm_apply]
    exact (mem_maximalIdeal _).1 hba

variable {K:Type*} [Field K] [NumberField K]

theorem adic_integer_henselian (v:FinPlace K):HenselianLocalRing (v.adicCompletionIntegers K):=
  henselian_of_equiv (completionAdicIntegersEquiv v).symm

theorem uniformizerFamily_exists (K:Type*) [Field K] [NumberField K]:
    ∃ p:∀ v:FinPlace K,v.adicCompletionIntegers K,IsUniformizerFamily p:=by
  choose p hp using (fun v:FinPlace K=>exists_irreducible (v.adicCompletionIntegers K))
  exact ⟨p,fun v=>(hp v).maximalIdeal_eq.symm⟩

theorem cosetSection_exists (K:Type*) [Field K] [NumberField K]:
    ∃ rep:∀ I:Ideal (𝓞 K),(𝓞 K⧸I)→𝓞 K,IsCosetSection rep:=by
  choose rep h using (fun I:Ideal (𝓞 K)=>Ideal.Quotient.mk_surjective (I:=I))
  exact ⟨rep,h⟩

theorem uniformizer_irreducible {v:FinPlace K}{p:v.adicCompletionIntegers K}
    (h:Ideal.span {p}=maximalIdeal _):Irreducible p:=
  (irreducible_iff_uniformizer p).2 h.symm

theorem restrictedHilbertSymbol_of_unit (v:FinPlace K)(p β:v.adicCompletionIntegers K)
    (h:IsUnit β):
    restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=
      localHilbertSymbol (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) p):=by
  obtain ⟨u,rfl⟩:=h
  unfold restrictedHilbertSymbol
  split
  · rfl
  · rename_i h
    exact (h ⟨u,rfl⟩).elim

theorem restrictedHilbertSymbol_of_nonunit (v:FinPlace K)(p β:v.adicCompletionIntegers K)
    (h:¬IsUnit β):
    restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=0:=by
  unfold restrictedHilbertSymbol
  split
  · rename_i H
    obtain ⟨u,hu⟩:=H
    exact (h ((IsFractionRing.injective (v.adicCompletionIntegers K) (v.adicCompletion K) hu) ▸ u.isUnit)).elim
  · rfl

theorem restrictedHilbertSymbol_of_square_congruence_iff (v:FinPlace K)
    {p β:v.adicCompletionIntegers K}(hp:Irreducible p)(hb:IsUnit β)
    (hs:∃ s w:v.adicCompletionIntegers K,β=s^2+4*w):
    restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=1 ↔
      ∃ z:v.adicCompletionIntegers K,z^2=β:=by
  let :=adic_integer_henselian v
  rw [restrictedHilbertSymbol_of_unit v p β hb]
  exact localHilbertSymbol_eq_one_iff_square hp hb hs

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
