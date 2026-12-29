module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ForestGeometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Binary cellular boundary and actual link multiplicities

Use the original periodic oriented plaquette and link types. Each
plaquette is incident to exactly four distinct links, and each link
to at most six plaquettes. The boundary kernel of a supported binary
mask is the actual parity kernel of its face-to-link incidence.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]

/-- The actual number of occupied faces incident on a link. -/
def edgeMultiplicity (A : Finset (Plaquette4D L)) (e : Link4D L) : ℕ :=
  (A.filter (fun p => e ∈ Finset.univ.image (plaquetteEdge p))).card

theorem edgeMultiplicity_pos_iff {A : Finset (Plaquette4D L)} {e : Link4D L} :
    0 < edgeMultiplicity A e ↔ e ∈ occupiedLinks A := by
  simp [edgeMultiplicity,Finset.card_pos,Finset.Nonempty,mem_occupiedLinks]

theorem edgeMultiplicity_le_six (A : Finset (Plaquette4D L)) (e : Link4D L) :
    edgeMultiplicity A e ≤ 6 := by
  have hsub : (A.filter (fun p => e ∈ Finset.univ.image (plaquetteEdge p))) ⊆
      (incidentSlots e).image Prod.fst := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hp).2
    exact mem_image.mpr ⟨(p,i),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (incidentSlots_card_le_six e))

omit [∀ i : Fin 4,NeZero (L i)] in
/-- Distinct boundary occurrences on a nonthin periodic plaquette. -/
theorem plaquetteEdge_injective_of_periods (hL : ∀ i,4 ≤ L i) (p : Plaquette4D L) :
    Function.Injective (plaquetteEdge p) := by
  intro i j h
  have hμ : p.val.1 ≠ shiftSite p.val.1 p.val.2.1 := periodicLink_noLoop hL (p.val.1,p.val.2.1)
  have hν : p.val.1 ≠ shiftSite p.val.1 p.val.2.2 := periodicLink_noLoop hL (p.val.1,p.val.2.2)
  have hne := ne_of_lt p.property
  fin_cases i <;> fin_cases j <;> simp_all [plaquetteEdge]

omit [∀ i : Fin 4,NeZero (L i)] in
theorem card_plaquette_edges (hL : ∀ i,4 ≤ L i) (p : Plaquette4D L) :
    (Finset.univ.image (plaquetteEdge p)).card = 4 := by
  rw [card_image_of_injective _ (plaquetteEdge_injective_of_periods hL p),card_univ]
  rfl

omit [∀ i : Fin 4,NeZero (L i)] in
theorem sum_edgeMultiplicity (hL : ∀ i,4 ≤ L i) (A : Finset (Plaquette4D L)) :
    (∑ e ∈ occupiedLinks A,edgeMultiplicity A e) = 4*A.card := by
  classical
  simp only [edgeMultiplicity,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ A,(Finset.univ.image (plaquetteEdge p)).card := by
      apply sum_congr rfl
      intro p hp
      rw [← card_filter]
      congr 1
      ext e
      simp only [mem_filter]
      exact ⟨And.right,fun he => ⟨mem_biUnion.mpr ⟨p,hp,he⟩,he⟩⟩
    _ = _ := by simp [card_plaquette_edges hL,mul_comm]

/-- Actual cellular boundary of a binary supported plaquette mask. -/
def binaryFaceBoundary (A : Finset (Plaquette4D L)) :
    (A → ZMod 2) →ₗ[ZMod 2] (Link4D L → ZMod 2) where
  toFun u e := ∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0
  map_add' u v := by
    funext e
    change (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p+v p else 0) =
      (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0) +
      (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then v p else 0)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by split <;> simp_all
  map_smul' c u := by
    funext e
    change (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then c*u p else 0) =
      c * (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0)
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by split <;> simp_all

/-- The true binary parity kernel K(A). -/
abbrev binaryKernel (A : Finset (Plaquette4D L)) := (binaryFaceBoundary A).ker

omit [∀ i : Fin 4,NeZero (L i)] in
theorem binaryFaceBoundary_one (A : Finset (Plaquette4D L)) (e : Link4D L) :
    binaryFaceBoundary A 1 e = (edgeMultiplicity A e : ZMod 2) := by
  classical
  change (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then (1 : ZMod 2) else 0) = _
  rw [edgeMultiplicity,card_filter]
  push_cast
  rw [← sum_attach A (fun p => if e ∈ Finset.univ.image (plaquetteEdge p) then (1:ZMod 2) else 0)]
  simp

omit [∀ i : Fin 4,NeZero (L i)] in
theorem one_mem_binaryKernel_iff (A : Finset (Plaquette4D L)) :
    (1 : A → ZMod 2) ∈ binaryKernel A ↔ ∀ e,Even (edgeMultiplicity A e) := by
  rw [LinearMap.mem_ker,funext_iff]
  simp only [binaryFaceBoundary_one,Pi.zero_apply,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

theorem evenMultiplicity_cases (A : Finset (Plaquette4D L))
    (hA : (1 : A → ZMod 2) ∈ binaryKernel A) {e : Link4D L} (he : e ∈ occupiedLinks A) :
    edgeMultiplicity A e = 2 ∨ edgeMultiplicity A e = 4 ∨ edgeMultiplicity A e = 6 := by
  have hp := edgeMultiplicity_pos_iff.mpr he
  have hs := edgeMultiplicity_le_six A e
  have heven := (one_mem_binaryKernel_iff A).mp hA e
  rcases heven with ⟨k,hk⟩
  omega

/-- The genuine singularity surplus Δ=2m−l. -/
def singularitySurplus (A : Finset (Plaquette4D L)) : ℕ :=
  2*A.card-(occupiedLinks A).card

/-- Auxiliary local surplus formula on even supports. -/
theorem singularitySurplus_eq_sum (hL : ∀ i,4 ≤ L i) (A : Finset (Plaquette4D L))
    (hA : (1 : A → ZMod 2) ∈ binaryKernel A) :
    singularitySurplus A =
      ∑ e ∈ occupiedLinks A,(edgeMultiplicity A e / 2 - 1) := by
  have hsum := sum_edgeMultiplicity hL A
  have htwice : (∑ e ∈ occupiedLinks A,(2*(edgeMultiplicity A e/2-1)+2)) =
      ∑ e ∈ occupiedLinks A,edgeMultiplicity A e := by
    apply sum_congr rfl
    intro e he
    rcases evenMultiplicity_cases A hA he with h | h | h <;> omega
  rw [sum_add_distrib,← mul_sum, sum_const,smul_eq_mul] at htwice
  unfold singularitySurplus
  omega


/-- Characteristic mask of a subset in the original supported coordinates. -/
def faceMask (A B : Finset (Plaquette4D L)) : A → ZMod 2 :=
  fun p => if p.val ∈ B then 1 else 0

omit [∀ i : Fin 4,NeZero (L i)] in
/-- The parity boundary of the actual characteristic mask is its
actual link incidence count, taken modulo two. -/
theorem binaryFaceBoundary_faceMask {A B : Finset (Plaquette4D L)} (hBA : B ⊆ A)
    (e : Link4D L) :
    binaryFaceBoundary A (faceMask A B) e = (edgeMultiplicity B e : ZMod 2) := by
  classical
  change (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then
    (if p.val ∈ B then (1 : ZMod 2) else 0) else 0) = _
  calc
    _ = ∑ p ∈ A, if e ∈ Finset.univ.image (plaquetteEdge p) then
        (if p ∈ B then (1 : ZMod 2) else 0) else 0 :=
      sum_attach A _
    _ = ∑ p ∈ A, if p ∈ B then
        (if e ∈ Finset.univ.image (plaquetteEdge p) then (1 : ZMod 2) else 0) else 0 := by
      apply sum_congr rfl
      intro p _
      split_ifs <;> rfl
    _ = ∑ p ∈ B, if e ∈ Finset.univ.image (plaquetteEdge p) then (1 : ZMod 2) else 0 := by
      rw [← sum_filter]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨And.right,fun hp => ⟨hBA hp,hp⟩⟩
    _ = _ := by
      rw [edgeMultiplicity,card_filter]
      push_cast
      simp

omit [∀ i : Fin 4,NeZero (L i)] in
theorem faceMask_mem_binaryKernel_iff {A B : Finset (Plaquette4D L)} (hBA : B ⊆ A) :
    faceMask A B ∈ binaryKernel A ↔ ∀ e,Even (edgeMultiplicity B e) := by
  rw [LinearMap.mem_ker,funext_iff]
  simp only [binaryFaceBoundary_faceMask hBA,Pi.zero_apply,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

/-- Actual cellular boundary of a binary link field at its vertices. -/
def binaryEdgeBoundary : (Link4D L → ZMod 2) →ₗ[ZMod 2] (Site4D L → ZMod 2) where
  toFun u v := ∑ e : Link4D L, ((if e.1 = v then u e else 0) +
    (if shiftSite e.1 e.2 = v then u e else 0))
  map_add' u w := by
    funext v
    change (∑ e : Link4D L, ((if e.1 = v then u e + w e else 0) +
      (if shiftSite e.1 e.2 = v then u e+w e else 0))) =
      (∑ e : Link4D L, ((if e.1 = v then u e else 0) +
        (if shiftSite e.1 e.2 = v then u e else 0))) +
      (∑ e : Link4D L, ((if e.1 = v then w e else 0) +
        (if shiftSite e.1 e.2 = v then w e else 0)))
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  map_smul' c u := by
    funext v
    change (∑ e : Link4D L, ((if e.1 = v then c*u e else 0) +
      (if shiftSite e.1 e.2 = v then c*u e else 0))) =
      c*(∑ e : Link4D L, ((if e.1 = v then u e else 0) +
        (if shiftSite e.1 e.2 = v then u e else 0)))
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem binaryPlaquetteBoundary_vertex (p : Plaquette4D L) (v : Site4D L)
    (a : ZMod 2) :
    (∑ j : Fin 4, ((if (plaquetteEdge p j).1 = v then a else 0) +
      (if shiftSite (plaquetteEdge p j).1 (plaquetteEdge p j).2 = v then a else 0))) = 0 := by
  rw [Fin.sum_univ_four]
  simp [plaquetteEdge,shiftSite_comm p.val.1 p.val.2.2 p.val.2.1]
  have hz (b : ZMod 2) : b+b=0 := by
    rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  calc
    _ = ((if p.val.1 = v then a else 0)+(if p.val.1 = v then a else 0)) +
      ((if shiftSite p.val.1 p.val.2.1 = v then a else 0)+
        (if shiftSite p.val.1 p.val.2.1 = v then a else 0)) +
      ((if shiftSite p.val.1 p.val.2.2 = v then a else 0)+
        (if shiftSite p.val.1 p.val.2.2 = v then a else 0)) +
      ((if shiftSite (shiftSite p.val.1 p.val.2.1) p.val.2.2 = v then a else 0)+
        (if shiftSite (shiftSite p.val.1 p.val.2.1) p.val.2.2 = v then a else 0)) := by ac_rfl
    _ = 0 := by simp [hz]

/-- Cellular boundary squared is zero on the true periodic lattice. -/
theorem binary_boundary_squared (hL : ∀ i,4 ≤ L i) (A : Finset (Plaquette4D L))
    (u : A → ZMod 2) :
    binaryEdgeBoundary (binaryFaceBoundary A u) = 0 := by
  classical
  funext v
  change (∑ e : Link4D L, ((if e.1 = v then
      (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0) else 0) +
    (if shiftSite e.1 e.2 = v then
      (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0) else 0))) = 0
  have he (e : Link4D L) :
      ((if e.1 = v then (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0) else 0) +
      (if shiftSite e.1 e.2 = v then (∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then u p else 0) else 0)) =
      ∑ p : A, if e ∈ Finset.univ.image (plaquetteEdge p.val) then
        ((if e.1 = v then u p else 0)+(if shiftSite e.1 e.2 = v then u p else 0)) else 0 := by
    by_cases h1 : e.1 = v
    · by_cases h2 : shiftSite e.1 e.2 = v
      · simp only [ite_eq_left h1,ite_eq_left h2]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
      · simp only [ite_eq_left h1,ite_eq_right h2,add_zero]
    · by_cases h2 : shiftSite e.1 e.2 = v
      · simp only [ite_eq_right h1,ite_eq_left h2,zero_add]
      · simp only [ite_eq_right h1,ite_eq_right h2,zero_add,ite_self,sum_const_zero]
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  rw [← sum_filter]
  have hF : ((Finset.univ : Finset (Link4D L)).filter
      (fun e => e ∈ Finset.univ.image (plaquetteEdge p.val))) =
      Finset.univ.image (plaquetteEdge p.val) := by ext; simp
  rw [hF,sum_image (plaquetteEdge_injective_of_periods hL p.val).injOn]
  exact binaryPlaquetteBoundary_vertex p.val v (u p)


/-- Support of an actual binary link field. -/
def binaryLinkSupport (u : Link4D L → ZMod 2) : Finset (Link4D L) :=
  Finset.univ.filter (fun e => u e ≠ 0)

private theorem binaryLinkSupport_mem (u : Link4D L → ZMod 2) (e : Link4D L) :
    e ∈ binaryLinkSupport u ↔ u e ≠ 0 := by simp [binaryLinkSupport]

/-- Every nonzero binary closed link field has at least four actual
links in its support. The proof pairs the boundary with a vertex
potential prescribed on a forest; it is the cellular no-cycles
property, not an assumption of a two-color torus. -/
theorem binaryClosedLink_support_ge_four (hL : ∀ i,4 ≤ L i)
    (u : Link4D L → ZMod 2) (hu : u ≠ 0) (hclosed : binaryEdgeBoundary u = 0) :
    4 ≤ (binaryLinkSupport u).card := by
  classical
  by_contra hsmall
  let F := binaryLinkSupport u
  have hF : F.Nonempty := by
    by_contra he
    apply hu
    funext e
    by_contra hne
    exact he ⟨e,(binaryLinkSupport_mem u e).mpr hne⟩
  obtain ⟨e0,he0⟩ := hF
  have hforest := periodicLink_acyclic_of_card_le_three hL F (by dsimp [F]; omega)
  let w (e : Link4D L) : Multiplicative (ZMod 2) :=
    Multiplicative.ofAdd (if e = e0 then 1 else 0)
  obtain ⟨g,hg⟩ := CompactGraph.exists_edgeAction_eq_one_of_acyclic
    Prod.fst (fun e => shiftSite e.1 e.2) F
    (fun e _ => periodicLink_noLoop hL e)
    (periodicLink_endpoints_injective hL).injOn hforest w
  let a (v : Site4D L) : ZMod 2 := Multiplicative.toAdd (g v)
  have hneg (z : ZMod 2) : -z = z := by
    have hz : z+z = 0 := by rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    exact neg_eq_of_add_eq_zero_right hz
  have hpin (e : Link4D L) (he : e ∈ F) :
      a e.1 + a (shiftSite e.1 e.2) = if e=e0 then 1 else 0 := by
    have hh := congrArg Multiplicative.toAdd (hg e he)
    change a e.1 + (if e=e0 then 1 else 0) + -a (shiftSite e.1 e.2) = 0 at hh
    rw [hneg] at hh
    have hj : a e.1+a (shiftSite e.1 e.2)+(if e=e0 then 1 else 0)=0 := by
      calc
        _ = a e.1+(if e=e0 then 1 else 0)+a (shiftSite e.1 e.2) := by ac_rfl
        _ = 0 := hh
    have h := neg_eq_of_add_eq_zero_left hj
    simpa only [hneg] using h.symm
  have hpair : (∑ e : Link4D L,u e*(a e.1+a (shiftSite e.1 e.2))) = 0 := by
    have hzero : (∑ v : Site4D L,binaryEdgeBoundary u v*a v) = 0 := by
      rw [hclosed]
      simp
    rw [← hzero]
    change _ = ∑ v : Site4D L,(∑ e : Link4D L, ((if e.1=v then u e else 0)+
      (if shiftSite e.1 e.2=v then u e else 0)))*a v
    simp_rw [sum_mul,add_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_add_distrib,mul_add]
    simp [ite_mul]
  have hone : (∑ e : Link4D L,u e*(a e.1+a (shiftSite e.1 e.2))) = u e0 := by
    rw [sum_eq_single e0]
    · rw [hpin e0 he0,ite_eq_left rfl,mul_one]
    · intro e _ hne
      by_cases he : e ∈ F
      · rw [hpin e he,ite_eq_right hne,mul_zero]
      · have hz : u e = 0 := by simpa [F,binaryLinkSupport_mem] using he
        rw [hz,zero_mul]
    · simp
  exact (binaryLinkSupport_mem u e0).mp he0 (hone.symm.trans hpair)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
