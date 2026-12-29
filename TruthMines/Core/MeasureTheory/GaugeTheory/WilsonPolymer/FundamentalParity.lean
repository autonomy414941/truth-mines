module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryIncidence
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ForestCumulants
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin

/-! # Exact center-sign parity for fundamental Haar cumulants

A sign flip on a single actual link preserves the product Haar measure.
A fundamental plaquette containing that link once changes sign. Thus
any odd link incidence kills the corresponding moment, and any odd
incidence of the full support kills every partition term of its joint
cumulant.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
open TruthMines.Core.Probability.FreeProbability

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]

/-- Flip one actual link by the antipodal center element of SU(2). -/
def linkCenterFlip (e : Link4D L) (U : GaugeConfig 2 L) : GaugeConfig 2 L :=
  fun f => (if f=e then su2NegOne else 1)*U f

theorem measurePreserving_linkCenterFlip (e : Link4D L) :
    MeasurePreserving (linkCenterFlip e) (Measure.pi (fun _ : Link4D L => sunHaar 2))
      (Measure.pi (fun _ : Link4D L => sunHaar 2)) := by
  exact measurePreserving_pi (μ:=fun _ : Link4D L => sunHaar 2)
    (ν:=fun _ : Link4D L => sunHaar 2)
    (f:=fun f u => (if f=e then su2NegOne else 1)*u)
      (fun f => measurePreserving_mul_left _ _)

omit [∀ i,NeZero (L i)] in
private theorem linkCenterFlip_val (e f : Link4D L) (U : GaugeConfig 2 L) :
    (linkCenterFlip e U f).val = if f=e then -(U f).val else (U f).val := by
  by_cases h : f=e <;> simp [linkCenterFlip,h,su2NegOne]

omit [∀ i,NeZero (L i)] in
private theorem linkCenterFlip_inv_val (e f : Link4D L) (U : GaugeConfig 2 L) :
    ((linkCenterFlip e U f)⁻¹).val = if f=e then -((U f)⁻¹).val else ((U f)⁻¹).val := by
  have hi (g : SUN 2) : (g⁻¹).val = g.valᴴ := by
    change (star g).val = g.valᴴ
    simp [Matrix.star_eq_conjTranspose]
  rw [hi,linkCenterFlip_val]
  by_cases h : f=e <;> simp [h,hi]

omit [∀ i,NeZero (L i)] in
private theorem mem_plaquette_four_links (p : Plaquette4D L) (e : Link4D L) :
    e ∈ univ.image (plaquetteEdge p) ↔
      plaquetteEdge p 0=e ∨ plaquetteEdge p 1=e ∨ plaquetteEdge p 2=e ∨ plaquetteEdge p 3=e := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    fin_cases i <;> simp_all
  · rintro (h|h|h|h)
    · exact mem_image.mpr ⟨0,mem_univ _,h⟩
    · exact mem_image.mpr ⟨1,mem_univ _,h⟩
    · exact mem_image.mpr ⟨2,mem_univ _,h⟩
    · exact mem_image.mpr ⟨3,mem_univ _,h⟩

private theorem centerFlip_plaquette_val (hL : ∀ i,4≤L i) (e : Link4D L)
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    (groupPlaquetteHolonomy (linkCenterFlip e U) p).val =
      if e ∈ univ.image (plaquetteEdge p) then -(groupPlaquetteHolonomy U p).val
      else (groupPlaquetteHolonomy U p).val := by
  have hinj := plaquetteEdge_injective_of_periods hL p
  have hn01 := hinj.ne (by decide : (0:Fin 4) ≠ 1)
  have hn02 := hinj.ne (by decide : (0:Fin 4) ≠ 2)
  have hn03 := hinj.ne (by decide : (0:Fin 4) ≠ 3)
  have hn12 := hinj.ne (by decide : (1:Fin 4) ≠ 2)
  have hn13 := hinj.ne (by decide : (1:Fin 4) ≠ 3)
  have hn23 := hinj.ne (by decide : (2:Fin 4) ≠ 3)
  change (linkCenterFlip e U (plaquetteEdge p 0)).val*
      (linkCenterFlip e U (plaquetteEdge p 1)).val*
      ((linkCenterFlip e U (plaquetteEdge p 2))⁻¹).val*
      ((linkCenterFlip e U (plaquetteEdge p 3))⁻¹).val = _
  rw [linkCenterFlip_val,linkCenterFlip_val,linkCenterFlip_inv_val,linkCenterFlip_inv_val]
  simp only [mem_plaquette_four_links]
  change _ = if plaquetteEdge p 0=e ∨ plaquetteEdge p 1=e ∨
      plaquetteEdge p 2=e ∨ plaquetteEdge p 3=e then
        -((U (plaquetteEdge p 0)).val*(U (plaquetteEdge p 1)).val*
          ((U (plaquetteEdge p 2))⁻¹).val*((U (plaquetteEdge p 3))⁻¹).val)
      else ((U (plaquetteEdge p 0)).val*(U (plaquetteEdge p 1)).val*
          ((U (plaquetteEdge p 2))⁻¹).val*((U (plaquetteEdge p 3))⁻¹).val)
  by_cases h0 : plaquetteEdge p 0=e <;> by_cases h1 : plaquetteEdge p 1=e <;>
    by_cases h2 : plaquetteEdge p 2=e <;> by_cases h3 : plaquetteEdge p 3=e
  all_goals first
    | exact (hn01 (h0.trans h1.symm)).elim
    | exact (hn02 (h0.trans h2.symm)).elim
    | exact (hn03 (h0.trans h3.symm)).elim
    | exact (hn12 (h1.trans h2.symm)).elim
    | exact (hn13 (h1.trans h3.symm)).elim
    | exact (hn23 (h2.trans h3.symm)).elim
    | simp [h0,h1,h2,h3]

/-- The native fundamental character term has the correct center sign
under the single-link flip, not an assumed parity rule. -/
theorem fundamentalCharacterFactor_centerFlip (hL : ∀ i,4≤L i) (β : ℝ) (e : Link4D L)
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    fundamentalCharacterFactor β (groupPlaquetteHolonomy (linkCenterFlip e U) p) =
      (if e∈univ.image (plaquetteEdge p) then (-1:ℂ) else 1)*
        fundamentalCharacterFactor β (groupPlaquetteHolonomy U p) := by
  rw [fundamentalCharacterFactor_apply,fundamentalCharacterFactor_apply,
    centerFlip_plaquette_val hL e U p]
  split_ifs <;> simp

private theorem fundamentalProduct_centerFlip (hL : ∀ i,4≤L i) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) (B : Finset (Plaquette4D L)) :
    (∏ p ∈ B,fundamentalCharacterFactor β (groupPlaquetteHolonomy (linkCenterFlip e U) p)) =
      (-1:ℂ)^(edgeMultiplicity B e)*
        ∏ p ∈ B,fundamentalCharacterFactor β (groupPlaquetteHolonomy U p) := by
  simp_rw [fundamentalCharacterFactor_centerFlip hL β e U]
  rw [prod_mul_distrib,← prod_filter]
  simp [edgeMultiplicity,prod_const]

/-- Every true Haar submoment with an odd link multiplicity vanishes. -/
theorem odd_link_fundamental_moment_zero (hL : ∀ i,4≤L i) (β : ℝ)
    (B : Finset (Plaquette4D L)) (e : Link4D L) (hodd : Odd (edgeMultiplicity B e)) :
    graphHaarMoment (sunHaar 2) (∏ p ∈ B,plaquetteClassObservable (fundamentalCharacterFactor β) p)=0 := by
  classical
  let F := ∏ p ∈ B,plaquetteClassObservable (fundamentalCharacterFactor β) p
  have hp := measurePreserving_linkCenterFlip e
  have hmatch : (∫ U,F (linkCenterFlip e U) ∂Measure.pi (fun _ : Link4D L => sunHaar 2)) =
      ∫ U,F U ∂Measure.pi (fun _ : Link4D L => sunHaar 2) := by
    rw [← integral_map hp.measurable.aemeasurable F.continuous.aestronglyMeasurable,hp.map_eq]
  have hf (U : GaugeConfig 2 L) : F (linkCenterFlip e U) =
      (-1:ℂ)^(edgeMultiplicity B e)*F U := by
    simp only [F,ContinuousMap.prod_apply,plaquetteClassObservable,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    exact fundamentalProduct_centerFlip hL β e U B
  simp_rw [hf] at hmatch
  rw [integral_const_mul] at hmatch
  obtain ⟨n,hn⟩ := hodd
  have he : edgeMultiplicity B e=2*n+1 := by omega
  have hsign : (-1:ℂ)^(edgeMultiplicity B e)= -1 := by rw [he,pow_succ,pow_mul]; norm_num
  rw [hsign,neg_one_mul] at hmatch
  have hz : 2*(∫ U,F U ∂Measure.pi (fun _ : Link4D L => sunHaar 2))=0 := by
    linear_combination -hmatch
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

omit [∀ i,NeZero (L i)] in
private theorem partition_sum_edgeMultiplicity (A : Finset (Plaquette4D L))
    (P : Finpartition A) (e : Link4D L) :
    (∑ B ∈ P.parts,edgeMultiplicity B e)=edgeMultiplicity A e := by
  classical
  have hu : P.parts.biUnion id=A := by
    ext p
    rw [mem_biUnion]
    constructor
    · rintro ⟨B,hB,hp⟩
      exact P.subset hB hp
    · intro hp
      exact ⟨P.part p,P.part_mem.mpr hp,P.mem_part hp⟩
  simp only [edgeMultiplicity,card_filter]
  calc
    _ = ∑ i ∈ P.parts.biUnion id,if e ∈ univ.image (plaquetteEdge i) then 1 else 0 :=
      (sum_biUnion P.disjoint).symm
    _ = _ := by rw [hu]

/-- A nonzero true fundamental Haar cumulant is necessarily supported
on an even incidence set of the actual lattice. -/
theorem fundamentalCumulant_evenSupport (hL : ∀ i,4≤L i) (β : ℝ)
    (A : Finset (Plaquette4D L)) (hne : fundamentalCumulant β A≠0) :
    (1 : A → ZMod 2) ∈ binaryKernel A := by
  classical
  apply (one_mem_binaryKernel_iff A).mpr
  intro e
  by_contra hodd
  apply hne
  unfold fundamentalCumulant classicalCumulant
  apply sum_eq_zero
  intro P _
  have hex : ∃ B∈P.parts,Odd (edgeMultiplicity B e) := by
    by_contra hn
    push Not at hn
    have hsum : (∑ B ∈ P.parts,edgeMultiplicity B e) % 2 = 0 := by
      apply Finset.sum_induction (p:=fun x : ℕ => x % 2 = 0)
      · intro x y hx hy
        omega
      · decide
      · intro B hB
        have he : Even (edgeMultiplicity B e) := Nat.not_odd_iff_even.mp (hn B hB)
        obtain ⟨m,hm⟩ := he
        omega
    rw [partition_sum_edgeMultiplicity A P e] at hsum
    exact hodd ⟨edgeMultiplicity A e/2,by omega⟩
  obtain ⟨B,hB,hBodd⟩ := hex
  unfold classicalMomentPart
  rw [prod_eq_zero hB (odd_link_fundamental_moment_zero hL β B e hBodd),mul_zero]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
