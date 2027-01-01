/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FrameOverlap

/-!
# Reduction by common coordinate permutation of a Gram pair

A common permutation of both physical orientations transports every
even-translation overlap by that same permutation of its displacement.
The two orientation signs cancel on each matched plane. Consequently
only relative axis permutations, not all ordered orientation pairs,
need separate integer arithmetic certificates.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def transportPlane (σ : Equiv.Perm (Fin 4)) (p : Plane) : Plane :=
  if h : σ p.val.1 < σ p.val.2 then ⟨(σ p.val.1,σ p.val.2),h⟩
  else ⟨(σ p.val.2,σ p.val.1),
    lt_of_le_of_ne (le_of_not_gt h) (fun e=>ne_of_lt p.property (σ.injective e.symm))⟩

def transportSign (σ : Equiv.Perm (Fin 4)) (p : Plane) : ℤ :=
  if σ p.val.1 < σ p.val.2 then 1 else -1

def transportFaceTerm (σ : Equiv.Perm (Fin 4)) (t : FaceZ4 × ℤ) : FaceZ4 × ℤ :=
  ((permSite σ t.1.1,transportPlane σ t.1.2),transportSign σ t.1.2*t.2)

theorem orientTerm_eq_transport (p : Fin 6) (t : FaceZ4 × ℤ) :
    orientTerm p t=transportFaceTerm (orientPerm p) t := by
  unfold orientTerm transportFaceTerm transportPlane transportSign
  dsimp only
  split <;> simp_all

theorem transportPlane_axes (σ : Equiv.Perm (Fin 4)) (p : Plane) :
    Wegner.planeAxesSet (transportPlane σ p) =
      (Wegner.planeAxesSet p).map σ.toEmbedding := by
  unfold transportPlane
  split <;> simp [Wegner.planeAxesSet]
  exact Finset.pair_comm _ _

theorem transportPlane_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (transportPlane σ) := by
  intro p q h
  apply Wegner.planeAxesSet_injective
  apply Finset.map_injective σ.toEmbedding
  rw [←transportPlane_axes,←transportPlane_axes,h]

theorem transportPlane_comp (σ τ : Equiv.Perm (Fin 4)) (p : Plane) :
    transportPlane σ (transportPlane τ p)=transportPlane (τ.trans σ) p := by
  apply Wegner.planeAxesSet_injective
  rw [transportPlane_axes,transportPlane_axes,transportPlane_axes,Finset.map_map]
  rfl

theorem transportSign_comp (σ τ : Equiv.Perm (Fin 4)) (p : Plane) :
    transportSign σ (transportPlane τ p)*transportSign τ p =
      transportSign (τ.trans σ) p := by
  by_cases h : τ p.val.1<τ p.val.2
  · simp [transportSign,transportPlane,h]
    rfl
  · by_cases k : σ (τ p.val.1)<σ (τ p.val.2)
    · have hk : ¬σ (τ p.val.2)<σ (τ p.val.1) := not_lt_of_gt k
      simp [transportSign,transportPlane,h,k,hk]
    · have hk : σ (τ p.val.2)<σ (τ p.val.1) :=
        lt_of_le_of_ne (le_of_not_gt k)
          (fun e=>ne_of_lt p.property (τ.injective (σ.injective e.symm)))
      simp [transportSign,transportPlane,h,k,hk]

theorem transportSign_sq (σ : Equiv.Perm (Fin 4)) (p : Plane) :
    transportSign σ p*transportSign σ p=1 := by
  unfold transportSign
  split <;> norm_num

theorem transportFaceTerm_comp (σ τ : Equiv.Perm (Fin 4)) (t : FaceZ4 × ℤ) :
    transportFaceTerm σ (transportFaceTerm τ t)=transportFaceTerm (τ.trans σ) t := by
  have hs : permSite σ (permSite τ t.1.1)=permSite (τ.trans σ) t.1.1 := rfl
  simp only [transportFaceTerm,hs,transportPlane_comp,←mul_assoc,transportSign_comp]

theorem faceClass_transport_eq_iff (σ : Equiv.Perm (Fin 4)) (p q : FaceZ4 × ℤ) :
    faceClass (transportFaceTerm σ p).1=faceClass (transportFaceTerm σ q).1 ↔
      faceClass p.1=faceClass q.1 := by
  rw [faceClass_eq_iff,faceClass_eq_iff]
  change (parity (permSite σ p.1.1)=parity (permSite σ q.1.1) ∧
    transportPlane σ p.1.2=transportPlane σ q.1.2) ↔ _
  constructor
  · rintro ⟨h,k⟩
    refine ⟨?_,transportPlane_injective σ k⟩
    funext i
    simpa [parity,permSite] using congrFun h (σ i)
  · rintro ⟨h,k⟩
    refine ⟨?_,congrArg (transportPlane σ) k⟩
    funext i
    exact congrFun h (σ.symm i)

theorem pair_overlapTerm_transport (σ : Equiv.Perm (Fin 4)) (p q : FaceZ4 × ℤ)
    (f : SiteZ4→ℚ) :
    pair (overlapTerm (transportFaceTerm σ p) (transportFaceTerm σ q)) f =
      pair (overlapTerm p q) (f ∘ permSite σ) := by
  by_cases h : faceClass p.1=faceClass q.1
  · have hc := (faceClass_transport_eq_iff σ p q).mpr h
    have hpq := ((faceClass_eq_iff _ _).mp h).2
    rw [overlapTerm,ite_eq_left hc,overlapTerm,ite_eq_left h]
    have hs : (fun i=>(permSite σ p.1.1 i-permSite σ q.1.1 i)/2)=
        permSite σ (fun i=>(p.1.1 i-q.1.1 i)/2) := rfl
    have hv : (transportSign σ p.1.2*p.2)*(transportSign σ q.1.2*q.2)=p.2*q.2 := by
      rw [←hpq]
      calc
        _ = (transportSign σ p.1.2*transportSign σ p.1.2)*(p.2*q.2) := by ring
        _ = _ := by rw [transportSign_sq,one_mul]
    simp only [pair_cons,pair_nil,add_zero,transportFaceTerm,hs,hv,Function.comp_apply]
  · have hc := fun e => h ((faceClass_transport_eq_iff σ p q).mp e)
    rw [overlapTerm,ite_eq_right hc,overlapTerm,ite_eq_right h]
    rfl

theorem pair_rawOverlap_transport (σ : Equiv.Perm (Fin 4)) (s t : Terms FaceZ4)
    (f : SiteZ4→ℚ) :
    pair (rawOverlap (s.map (transportFaceTerm σ)) (t.map (transportFaceTerm σ))) f =
      pair (rawOverlap s t) (f ∘ permSite σ) := by
  have hrow (p : FaceZ4 × ℤ) :
      pair ((t.map (transportFaceTerm σ)).flatMap (overlapTerm (transportFaceTerm σ p))) f =
        pair (t.flatMap (overlapTerm p)) (f ∘ permSite σ) := by
    induction t with
    | nil => rfl
    | cons q t ih =>
      simp only [List.map_cons,List.flatMap_cons,pair_append,ih,
        pair_overlapTerm_transport]
  induction s with
  | nil => rfl
  | cons p s ih =>
    change pair ((t.map (transportFaceTerm σ)).flatMap (overlapTerm (transportFaceTerm σ p)) ++
      rawOverlap (s.map (transportFaceTerm σ)) (t.map (transportFaceTerm σ))) f =
      pair (t.flatMap (overlapTerm p) ++ rawOverlap s t) (f ∘ permSite σ)
    rw [pair_append,pair_append,hrow,ih]

theorem transport_orientTerms (σ : Equiv.Perm (Fin 4)) (a p : Fin 6)
    (h : (orientPerm a).trans σ=orientPerm p) (t : Terms FaceZ4) :
    (orientTerms a t).map (transportFaceTerm σ)=orientTerms p t := by
  simp only [orientTerms,List.map_map,Function.comp_def,orientTerm_eq_transport,
    transportFaceTerm_comp,h]
  apply List.map_congr_left
  intro x _
  exact (orientTerm_eq_transport p x).symm

/-- The representative table is checked by actual permutation equality.
There are eleven upper-triangular representatives. -/
def relativePair : Fin 6→Fin 6→Fin 6×Fin 6 :=
  ![![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)],
    ![(1,0),(0,0),(1,2),(1,3),(0,5),(0,4)],
    ![(2,0),(2,1),(0,0),(0,5),(1,3),(2,5)],
    ![(3,0),(3,1),(3,2),(0,0),(1,2),(3,5)],
    ![(4,0),(4,1),(4,2),(4,3),(0,0),(4,5)],
    ![(5,0),(5,1),(5,2),(5,3),(5,4),(0,0)]]

def relativeTransport (p q : Fin 6) : Equiv.Perm (Fin 4) :=
  (orientPerm (relativePair p q).1).symm.trans (orientPerm p)

theorem relativeTransport_left (p q : Fin 6) :
    (orientPerm (relativePair p q).1).trans (relativeTransport p q)=orientPerm p := by
  ext i
  simp [relativeTransport]

theorem relativeTransport_right (p q : Fin 6) :
    (orientPerm (relativePair p q).2).trans (relativeTransport p q)=orientPerm q := by
  have ht : ∀ (p q : Fin 6) (i : Fin 4),
      relativeTransport p q (orientPerm (relativePair p q).2 i)=orientPerm q i := by decide
  apply Equiv.ext
  intro i
  exact ht p q i

def transportShifts (σ : Equiv.Perm (Fin 4)) (t : Terms SiteZ4) : Terms SiteZ4 :=
  t.map fun p=>(permSite σ p.1,p.2)

theorem pair_transportShifts (σ : Equiv.Perm (Fin 4)) (t : Terms SiteZ4) (f : SiteZ4→ℚ) :
    pair (transportShifts σ t) f=pair t (f ∘ permSite σ) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    change (p.2:ℚ)*f (permSite σ p.1)+pair (transportShifts σ t) f =
      (p.2:ℚ)*f (permSite σ p.1)+pair t (f ∘ permSite σ)
    rw [ih]

theorem sumAbs_transportShifts (σ : Equiv.Perm (Fin 4)) (t : Terms SiteZ4) :
    sumAbsNumerator (transportShifts σ t)=sumAbsNumerator t := by
  simp [transportShifts,sumAbsNumerator,List.map_map,Function.comp_def]

def relativeUpperOverlap (t : Terms FaceZ4) (p q : Fin 6) : Terms SiteZ4 :=
  transportShifts (relativeTransport p q)
    (overlapNumerators t (relativePair p q).1 (relativePair p q).2)

theorem pair_relativeUpperOverlap (t : Terms FaceZ4) (p q : Fin 6) (f : SiteZ4→ℚ) :
    pair (relativeUpperOverlap t p q) f=pair (overlapNumerators t p q) f := by
  rw [relativeUpperOverlap,pair_transportShifts,pair_overlapNumerators,pair_overlapNumerators]
  rw [←pair_rawOverlap_transport (relativeTransport p q)]
  rw [transport_orientTerms _ _ _ (relativeTransport_left p q),
    transport_orientTerms _ _ _ (relativeTransport_right p q)]

def relativeOverlapNumerators (t : Terms FaceZ4) (p q : Fin 6) : Terms SiteZ4 :=
  if p≤q then relativeUpperOverlap t p q else reverseShifts (relativeUpperOverlap t q p)

theorem pair_relativeOverlapNumerators (t : Terms FaceZ4) (p q : Fin 6) (f : SiteZ4→ℚ) :
    pair (relativeOverlapNumerators t p q) f=
      pair (rawOverlap (orientTerms p t) (orientTerms q t)) f := by
  by_cases h : p≤q
  · rw [relativeOverlapNumerators,ite_eq_left h,pair_relativeUpperOverlap,pair_overlapNumerators]
  · have h' : q≤p := le_of_not_ge h
    rw [relativeOverlapNumerators,ite_eq_right h,pair_reverseShifts,pair_relativeUpperOverlap]
    have hrev : overlapNumerators t p q = reverseShifts (overlapNumerators t q p) := by
      rw [overlapNumerators,ite_eq_right h,overlapNumerators,ite_eq_left h']
    rw [←pair_overlapNumerators t p q f,hrev,pair_reverseShifts]

theorem sumAbs_relativeOverlap_of_le (t : Terms FaceZ4) (p q : Fin 6) (h : p≤q) :
    sumAbsNumerator (relativeOverlapNumerators t p q) =
      sumAbsNumerator (overlapNumerators t (relativePair p q).1 (relativePair p q).2) := by
  rw [relativeOverlapNumerators,ite_eq_left h,relativeUpperOverlap,sumAbs_transportShifts]

theorem sumAbs_relativeOverlap_symm (t : Terms FaceZ4) (p q : Fin 6) :
    sumAbsNumerator (relativeOverlapNumerators t p q)=
      sumAbsNumerator (relativeOverlapNumerators t q p) := by
  rcases lt_trichotomy p q with h|h|h
  · simp [relativeOverlapNumerators,h.le,h.not_ge,sumAbs_reverseShifts]
  · simp [h]
  · simp [relativeOverlapNumerators,h.le,h.not_ge,sumAbs_reverseShifts]

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
