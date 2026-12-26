/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.MeasureTheory.InverseCoset
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Compact normalized lattice averaging on a genuine rational quotient. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical Pointwise ENNReal
namespace TruthMines.Core.MeasureTheory
open TruthMines.Core.MeasureTheory.InverseCoset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (H J : Subgroup G) (Λ : Subgroup H) [Countable Λ] [Countable J]
variable {I : Type*} [Countable I]
variable (l : I→J) (e : Λ×I≃J)
variable (he : ∀ a i, ((e (a,i)).val : G)=(a.val.val : G)*(l i).val)
variable (σ : I→H≃ᵐ H) (τ : I→Λ≃Λ)
variable (hσ : ∀ i u,(σ i u).val=(l i).val*u.val*(l i).val⁻¹)
variable (hτ : ∀ i a,(τ i a).val.val=(l i).val*a.val.val*(l i).val⁻¹)
variable (η : Measure H) [SFinite η] [η.IsMulLeftInvariant] [η.IsInvInvariant]
variable (hη : ∀ i,MeasurePreserving (σ i) η η)
variable {C : Set H} (hC : IsFundamentalDomain Λ C η) (hCvol : η C=1)
variable {D : Set G} (hDmeas : MeasurableSet D)
variable (hDexact : ∀ x : G,∃! j : J,j.val*x∈D)

include he hσ hτ hη hC hCvol hDmeas hDexact in
omit [SecondCountableTopology G] [Countable J] [SFinite η] in
private theorem normalized_lattice_average_kernel (x : G) :
    (∫⁻ u in C,∑' j : J,D.indicator (fun _=> (1:ℝ≥0∞)) (u.val⁻¹*j.val*x) ∂η)=1 := by
  let q : G→ℝ≥0∞ := D.indicator fun _=>1
  have hq : Measurable q := measurable_const.indicator hDmeas
  have hK (u : H) : (∑' j : J,q (j.val*u.val*x))=1 := by
    obtain ⟨j,hj,huniq⟩ := hDexact (u.val*x)
    rw [tsum_eq_single j]
    · exact indicator_of_mem (by simpa [mul_assoc] using hj) _
    · intro k hk
      exact indicator_of_notMem (fun h=>hk (huniq k (by simpa [mul_assoc] using h))) _
  let A (i : I) : H→ℝ≥0∞ := fun u=>q (u.val*(l i).val*x)
  have hA (i : I) : Measurable (A i) := hq.comp ((measurable_subtype_coe.mul_const _).mul_const _)
  let f (u : H) (j : J) := q (u.val⁻¹*j.val*x)
  let g (u : H) (j : J) := q (j.val*u.val*x)
  have hf (j : J) : Measurable (fun u=>f u j) :=
    hq.comp ((measurable_subtype_coe.inv.mul_const _).mul_const _)
  have hg (j : J) : Measurable (fun u=>g u j) :=
    hq.comp ((measurable_subtype_coe.const_mul _).mul_const _)
  have hf_tile (i : I) :
      (∫⁻ u in C,∑' a : Λ,f u (e (a,i)) ∂η)=∫⁻ v,A i v ∂η := by
    let B : H→ℝ≥0∞ := fun v=>A i v⁻¹
    have hB : Measurable B := (hA i).comp measurable_inv
    have hterm (u : H) (a : Λ) : f u (e (a,i))=B (a⁻¹ • u) := by
      dsimp [f,B,A]
      rw [he]
      congr 1
      change u.val⁻¹*(a.val.val*(l i).val)*x =
        ((a.val⁻¹*u)⁻¹).val*(l i).val*x
      simp [Subgroup.coe_mul,mul_inv_rev,mul_assoc]
    calc
      _ = ∫⁻ u in C,∑' a : Λ,B (a • u) ∂η := by
        apply lintegral_congr
        intro u
        simp_rw [hterm]
        exact (Equiv.inv Λ).tsum_eq (fun a=>B (a • u))
      _ = ∑' a : Λ,∫⁻ u in C,B (a • u) ∂η := by
        exact lintegral_tsum (f:=fun a u=>B (a • u))
          (fun a=>(hB.comp (measurable_const_smul a)).aemeasurable)
      _ = ∫⁻ v,B v ∂η := (hC.lintegral_eq_tsum'' B).symm
      _ = _ := η.measurePreserving_inv.lintegral_comp (hA i)
  have hg_tile (i : I) :
      (∫⁻ u in C,∑' a : Λ,g u (e (a,i)) ∂η)=∫⁻ v,A i v ∂η := by
    let B : H→ℝ≥0∞ := fun v=>q ((l i).val*v.val*x)
    have hB : Measurable B := hq.comp ((measurable_subtype_coe.const_mul _).mul_const _)
    have hterm (u : H) (a : Λ) : g u (e (τ i a,i))=B (a • u) := by
      dsimp [g,B]
      rw [he,hτ]
      change q ((l i).val*a.val.val*(l i).val⁻¹*(l i).val*u.val*x) =
        q ((l i).val*(a.val*u).val*x)
      simp [Subgroup.coe_mul,mul_assoc]
    calc
      _ = ∫⁻ u in C,∑' a : Λ,B (a • u) ∂η := by
        apply lintegral_congr
        intro u
        rw [← (τ i).tsum_eq (fun a=>g u (e (a,i)))]
        exact tsum_congr (hterm u)
      _ = ∑' a : Λ,∫⁻ u in C,B (a • u) ∂η := by
        exact lintegral_tsum (f:=fun a u=>B (a • u))
          (fun a=>(hB.comp (measurable_const_smul a)).aemeasurable)
      _ = ∫⁻ v,B v ∂η := (hC.lintegral_eq_tsum'' B).symm
      _ = ∫⁻ v,A i (σ i v) ∂η := by
        apply lintegral_congr
        intro v
        dsimp [A,B]
        rw [hσ]
        simp only [mul_assoc,inv_mul_cancel_left]
      _ = _ := (hη i).lintegral_comp (hA i)
  have unfold (p : H→J→ℝ≥0∞) (hp : ∀ j,Measurable (fun u=>p u j)) :
      (∫⁻ u in C,∑' j : J,p u j ∂η)=
        ∑' i : I,∫⁻ u in C,∑' a : Λ,p u (e (a,i)) ∂η := by
    calc
      _ = ∫⁻ u in C,∑' i : I,∑' a : Λ,p u (e (a,i)) ∂η := by
        apply lintegral_congr
        intro u
        rw [←e.tsum_eq (p u),ENNReal.tsum_prod',ENNReal.tsum_comm]
      _ = _ := lintegral_tsum (fun i=>(Measurable.tsum (fun a=>hp (e (a,i)))).aemeasurable)
  change (∫⁻ u in C,∑' j : J,f u j ∂η)=1
  calc
    _ = ∑' i : I,∫⁻ u in C,∑' a : Λ,f u (e (a,i)) ∂η := unfold f hf
    _ = ∑' i : I,∫⁻ v,A i v ∂η := tsum_congr hf_tile
    _ = ∑' i : I,∫⁻ u in C,∑' a : Λ,g u (e (a,i)) ∂η := (tsum_congr hg_tile).symm
    _ = ∫⁻ u in C,∑' j : J,g u j ∂η := (unfold g hg).symm
    _ = ∫⁻ u in C,(1:ℝ≥0∞) ∂η := lintegral_congr hK
    _ = _ := by simp [hCvol]

variable (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
variable (hD : IsFundamentalDomain J D μ)

include he hσ hτ hη hC hCvol hDmeas hDexact hD in
/-- Compact normalized lattice averaging preserves integrals over the
genuine rational domain, provided the lattice and ambient subgroup
are normalized by the other rational coset representatives. -/
theorem lintegral_normalized_lattice_average
    (F : G→ℝ≥0∞) (hF : Measurable F)
    (hFinv : ∀ (j : J) x,F (j.val*x)=F x) :
    (∫⁻ x in D,∫⁻ u in C,F (u.val*x) ∂η ∂μ)=∫⁻ x in D,F x ∂μ := by
  let q : G→ℝ≥0∞ := D.indicator fun _=>1
  have hq : Measurable q := measurable_const.indicator hDmeas
  have h1 : Measurable (fun p : G×H=>F (p.2.val*p.1)) :=
    hF.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  let B (u : H) (x : G) := q (u.val⁻¹*x)*F x
  have hB (u : H) : Measurable (B u) :=
    (hq.comp (measurable_const_mul _)).mul hF
  have hBprod : Measurable (fun p : H×G=>B p.1 p.2) := by
    unfold B
    exact (hq.comp (((measurable_subtype_coe.comp measurable_fst).inv).mul measurable_snd)).mul
      (hF.comp measurable_snd)
  have hchange (u : H) : (∫⁻ x in D,F (u.val*x) ∂μ)=∫⁻ x,B u x ∂μ := by
    rw [←(measurePreserving_mul_left μ u.val).lintegral_comp (hB u)]
    have he : (fun x=>B u (u.val*x))=D.indicator (fun x=>F (u.val*x)) := by
      funext x
      dsimp [B]
      rw [←mul_assoc,inv_mul_cancel,one_mul]
      by_cases hx:x∈D
      · simp [q,hx]
      · simp [q,hx]
    rw [he,lintegral_indicator hDmeas]
  have hperiod (u : H) :
      (∫⁻ x,B u x ∂μ)=∫⁻ x in D,∑' j : J,B u (j.val*x) ∂μ := by
    rw [hD.lintegral_eq_tsum'' (B u)]
    exact (lintegral_tsum (f:=fun j : J=>fun x=>B u (j.val*x))
      (fun j=>((hB u).comp (measurable_const_mul _)).aemeasurable)).symm
  have hP : Measurable (fun p : H×G=>∑' j : J,B p.1 (j.val*p.2)) :=
    Measurable.tsum fun j=>hBprod.comp (measurable_fst.prodMk (measurable_snd.const_mul _))
  have hterms (u : H) (x : G) :
      (∑' j : J,B u (j.val*x))=F x*(∑' j : J,q (u.val⁻¹*j.val*x)) := by
    simp only [B,hFinv,mul_assoc]
    rw [ENNReal.tsum_mul_right,mul_comm]
  calc
    _ = ∫⁻ u in C,∫⁻ x in D,F (u.val*x) ∂μ ∂η :=
      lintegral_lintegral_swap h1.aemeasurable
    _ = ∫⁻ u in C,∫⁻ x,B u x ∂μ ∂η := lintegral_congr hchange
    _ = ∫⁻ u in C,∫⁻ x in D,∑' j : J,B u (j.val*x) ∂μ ∂η := lintegral_congr hperiod
    _ = ∫⁻ x in D,∫⁻ u in C,∑' j : J,B u (j.val*x) ∂η ∂μ :=
      lintegral_lintegral_swap hP.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      simp_rw [hterms]
      rw [lintegral_const_mul (f:=fun u : H=>∑' j : J,q (u.val⁻¹*j.val*x)) _
        (Measurable.tsum (fun j=>hq.comp
          ((measurable_subtype_coe.inv.mul_const _).mul_const _)))]
      rw [normalized_lattice_average_kernel H J Λ l e he σ τ hσ hτ η hη hC hCvol hDmeas hDexact x,mul_one]


include he hσ hτ hη hC hCvol hDmeas hDexact hD in
/-- Compact lattice averaging preserves the genuine quotient pushforward
of the ambient domain measure. -/
theorem map_normalized_lattice_average :
    ((μ.restrict D).prod (η.restrict C)).map
      (fun p : G×H=>inverseCoset J (p.2.val*p.1)) =
    (μ.restrict D).map (inverseCoset J) := by
  let q := inverseCoset J
  have hq : Measurable q := measurable_inverseCoset J
  let a (p : G×H) := q (p.2.val*p.1)
  have ha : Measurable a := hq.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  apply Measure.ext
  intro s hs
  let k : G⧸J→ℝ≥0∞ := s.indicator fun _=>1
  have hk : Measurable k := measurable_const.indicator hs
  let f : G→ℝ≥0∞ := k∘q
  have hf : Measurable f := hk.comp hq
  have hfinv (j : J) (g : G) : f (j.val*g)=f g := by
    dsimp [f,q]
    rw [inverseCoset_subgroup_mul]
  calc
    _ = ∫⁻ p,k (a p) ∂((μ.restrict D).prod (η.restrict C)) := by
      rw [←lintegral_indicator_one hs]
      exact lintegral_map hk ha
    _ = ∫⁻ g in D,∫⁻ u in C,f (u.val*g) ∂η ∂μ :=
      lintegral_prod _ (hk.comp ha).aemeasurable
    _ = ∫⁻ g in D,f g ∂μ :=
      lintegral_normalized_lattice_average H J Λ l e he σ τ hσ hτ η hη hC hCvol hDmeas hDexact μ hD f hf hfinv
    _ = _ := by
      rw [←lintegral_indicator_one hs]
      exact (lintegral_map hk hq).symm

end TruthMines.Core.MeasureTheory
end
