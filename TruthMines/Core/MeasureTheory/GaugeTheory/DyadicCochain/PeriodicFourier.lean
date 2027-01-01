/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalBloch

/-!
# Finite periodic Fourier diagonalization

Use Mathlib's actual complete finite abelian character basis on the
coarse periodic torus, and its exact character orthogonality. The
literal ordered physical words act linearly on each Fourier fiber.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]

def modeCoeff (f : FineLink K→ℂ) (ψ : CellChar K) : FourierCell :=
  fun v i=>(AddChar.complexBasis (Site4D K)).repr (fun c=>f (c,(v,i))) ψ

theorem modeCoeff_expand (f : FineLink K→ℂ) :
    f=∑ ψ : CellChar K,modeField K ψ (modeCoeff K f ψ) := by
  funext e
  have h := congrFun ((AddChar.complexBasis (Site4D K)).sum_repr
    (fun c=>f (c,e.2))) e.1
  simpa [modeField,modeCoeff,AddChar.complexBasis_apply,Finset.sum_apply,mul_comm] using h.symm

def modePhase (ψ : CellChar K) : FourierLink := Classical.choose (exists_halfPhase K ψ)

theorem modePhase_unit (ψ : CellChar K) : ∀ i,‖modePhase K ψ i‖=1 :=
  (Classical.choose_spec (exists_halfPhase K ψ)).1

theorem modePhase_re (ψ : CellChar K) : ∀ i,0≤(modePhase K ψ i).re :=
  (Classical.choose_spec (exists_halfPhase K ψ)).2.1

theorem modePhase_square (ψ : CellChar K) : ∀ i,modePhase K ψ i^2=ψ (coarseAxis K i) :=
  (Classical.choose_spec (exists_halfPhase K ψ)).2.2

def aliasCoeff (f : FineLink K→ℂ) (ψ : CellChar K) : FourierCell :=
  aliasForward (modePhase K ψ) (modeCoeff K f ψ)

theorem modeCoeff_alias (f : FineLink K→ℂ) (ψ : CellChar K) :
    aliasInverse (modePhase K ψ) (aliasCoeff K f ψ)=modeCoeff K f ψ :=
  aliasInverse_forward (modePhase_unit K ψ) _

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem signedWord_sum {I : Type*} [Fintype I] (f : I→FineLink K→ℂ)
    (c : Site4D K) (w : List Occurrence) :
    signedWord K (∑ i,f i) c w=∑ i,signedWord K (f i) c w := by
  induction w with
  | nil=>simp [signedWord]
  | cons p w ih=>
    change signedOccurrence K (∑ i,f i) c p+signedWord K (∑ i,f i) c w=_
    rw [ih]
    simp only [signedWord,List.map_cons,List.sum_cons,Finset.sum_add_distrib,signedOccurrence,
      Finset.sum_apply]
    split <;> simp [Finset.sum_neg_distrib]

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem blockValue_sum {I : Type*} [Fintype I] (f : I→FineLink K→ℂ)
    (c : Site4D K) (μ : Axis) :
    blockValue K (∑ i,f i) c μ=∑ i,blockValue K (f i) c μ := by
  simp only [blockValue,signedWord_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem plaquette_characterExpansion (f : FineLink K→ℂ)
    (c : Site4D K) (v : Vertex) (r : Plane) :
    signedWord K f c (plaquetteWord v r)=
      ∑ ψ : CellChar K,ψ c*scalarAliasInverse (modePhase K ψ)
        (curlAlias (modePhase K ψ) (aliasCoeff K f ψ) r) v := by
  conv_lhs => rw [modeCoeff_expand K f,signedWord_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [← modeCoeff_alias K f ψ,mode_plaquette K ψ _
    (modePhase_unit K ψ) (modePhase_square K ψ)]

theorem block_characterExpansion (f : FineLink K→ℂ)
    (c : Site4D K) (μ : Axis) :
    blockValue K f c μ =
      ∑ ψ : CellChar K,ψ c*((1/4:ℂ)*genuineCellBlock (modePhase K ψ) (aliasCoeff K f ψ) μ) := by
  conv_lhs => rw [modeCoeff_expand K f,blockValue_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [← modeCoeff_alias K f ψ,mode_blockValue K ψ _
    (modePhase_unit K ψ) (modePhase_square K ψ)]
  ring

private theorem char_orthogonal (ψ χ : CellChar K) :
    (∑ c : Site4D K,starRingEnd ℂ (ψ c)*χ c)=
      if ψ=χ then (Fintype.card (Site4D K):ℂ) else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole ψ χ
  rw [RCLike.wInner_cWeight_eq_expect,Fintype.expect_eq_sum_div_card] at h
  have hc : (Fintype.card (Site4D K):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' := (div_eq_iff hc).mp h
  simpa [RCLike.inner_apply,mul_comm,apply_ite] using h'

theorem character_parseval (a : CellChar K→ℂ) :
    (∑ c : Site4D K,Complex.normSq (∑ ψ : CellChar K,ψ c*a ψ))=
      (Fintype.card (Site4D K):ℝ)*(∑ ψ : CellChar K,Complex.normSq (a ψ)) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [Complex.normSq_eq_conj_mul_self,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  have he (c : Site4D K) (ψ χ : CellChar K) :
      (starRingEnd ℂ (ψ c)*starRingEnd ℂ (a ψ))*(χ c*a χ)=
      (starRingEnd ℂ (ψ c)*χ c)*(starRingEnd ℂ (a ψ)*a χ) := by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,char_orthogonal]
  rw [Finset.sum_eq_single ψ]
  · simp
  · intro χ _ h
    simp [Ne.symm h]
  · simp

def scalarFieldEnergy (f : FineLink K→ℂ) : ℝ :=
  ∑ e : CellEdge,∑ c : Site4D K,Complex.normSq (f (c,e))

theorem scalarFieldEnergy_parseval (f : FineLink K→ℂ) :
    scalarFieldEnergy K f=(Fintype.card (Site4D K):ℝ)*
      ∑ ψ : CellChar K,cellEnergy (modeCoeff K f ψ) := by
  unfold scalarFieldEnergy
  have he (e : CellEdge) : (∑ c : Site4D K,Complex.normSq (f (c,e))) =
      (Fintype.card (Site4D K):ℝ)*∑ ψ : CellChar K,
        Complex.normSq (modeCoeff K f ψ e.1 e.2) := by
    have h (c : Site4D K) : f (c,e)=
        ∑ ψ : CellChar K,ψ c*modeCoeff K f ψ e.1 e.2 := by
      simpa [Finset.sum_apply,modeField] using congrFun (modeCoeff_expand K f) (c,e)
    simp_rw [h]
    exact character_parseval K _
  simp_rw [he,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Fintype.sum_prod_type]
  rfl

theorem scalarWilsonForm_parseval (f : FineLink K→ℂ) :
    scalarWilsonForm K f=(Fintype.card (Site4D K):ℝ)*
      ∑ ψ : CellChar K,cellCurl (modePhase K ψ) (aliasCoeff K f ψ) := by
  unfold scalarWilsonForm
  rw [Finset.sum_comm]
  simp_rw [plaquetteRowWord,plaquette_characterExpansion,character_parseval,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Fintype.sum_prod_type,curlAlias_energy _ (modePhase_unit K ψ)]

theorem scalarBlockingForm_parseval (f : FineLink K→ℂ) :
    scalarBlockingForm K f=(Fintype.card (Site4D K):ℝ)*
      ∑ ψ : CellChar K,2*fourierEnergy (genuineCellBlock (modePhase K ψ) (aliasCoeff K f ψ)) := by
  unfold scalarBlockingForm
  change (∑ c : Site4D K,∑ μ : Axis,32*Complex.normSq (blockValue K f c μ))=_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [block_characterExpansion,character_parseval,← Finset.mul_sum]
  have h : (∑ μ : Axis,∑ ψ : CellChar K,
      Complex.normSq ((1/4:ℂ)*genuineCellBlock (modePhase K ψ) (aliasCoeff K f ψ) μ))=
      ∑ ψ : CellChar K,∑ μ : Axis,
        Complex.normSq ((1/4:ℂ)*genuineCellBlock (modePhase K ψ) (aliasCoeff K f ψ) μ) :=
    Finset.sum_comm
  rw [h]
  calc
    _ = (Fintype.card (Site4D K):ℝ)*(∑ ψ : CellChar K,32*(∑ μ : Axis,
        Complex.normSq ((1/4:ℂ)*genuineCellBlock (modePhase K ψ) (aliasCoeff K f ψ) μ))) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      apply congrArg (fun x : ℝ=>(Fintype.card (Site4D K):ℝ)*x)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [Finset.mul_sum,blockAlias_energy]

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
