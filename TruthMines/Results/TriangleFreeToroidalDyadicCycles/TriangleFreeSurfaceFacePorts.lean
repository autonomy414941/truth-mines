module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceEventFlow

/-!
# Separate receiving slots along a facial boundary

A direct transfer occupies both endpoints of its accepting edge.
A semitransfer occupies only the cubic vertex at its receiving corner.
Both sides of that corner see hexagons, so it shares no occupied
direct-transfer endpoint.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

theorem two_plus_one_port_count {D S P : Type*} [DecidableEq P] (Dset : Finset D)
    (Sset : Finset S) (ports : Finset P) (p q : D → P) (r : S → P)
    (hp : ∀ d ∈ Dset, p d ∈ ports) (hq : ∀ d ∈ Dset, q d ∈ ports)
    (hr : ∀ s ∈ Sset, r s ∈ ports)
    (hpi : Set.InjOn p (↑Dset : Set D)) (hqi : Set.InjOn q (↑Dset : Set D))
    (hri : Set.InjOn r (↑Sset : Set S))
    (hpq : ∀ d ∈ Dset, ∀ e ∈ Dset, p d ≠ q e)
    (hpr : ∀ d ∈ Dset, ∀ e ∈ Sset, p d ≠ r e)
    (hqr : ∀ d ∈ Dset, ∀ e ∈ Sset, q d ≠ r e) :
    2 * Dset.card + Sset.card ≤ ports.card := by
  classical
  let P₁ := Dset.image p
  let P₂ := Dset.image q
  let P₃ := Sset.image r
  have h1 : P₁ ⊆ ports := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hp a ha
  have h2 : P₂ ⊆ ports := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hq a ha
  have h3 : P₃ ⊆ ports := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hr a ha
  have hd₁₂ : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    exact hpq a ha b hb (hax.trans hbx.symm)
  have hd₁₃ : Disjoint P₁ P₃ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    exact hpr a ha b hb (hax.trans hbx.symm)
  have hd₂₃ : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    exact hqr a ha b hb (hax.trans hbx.symm)
  have hn := Finset.card_le_card (Finset.union_subset (Finset.union_subset h1 h2) h3)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd₁₃, hd₂₃⟩),
    Finset.card_union_of_disjoint hd₁₂] at hn
  have hC1 : P₁.card = Dset.card := Finset.card_image_of_injOn hpi
  have hC2 : P₂.card = Dset.card := Finset.card_image_of_injOn hqi
  have hC3 : P₃.card = Sset.card := Finset.card_image_of_injOn hri
  omega

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def semiReceiverDart (d : G.Dart) : G.Dart := (R.next (R.spoke d).symm).symm

def semiPort (d : G.Dart) : G.Dart := R.faceStep (R.semiReceiverDart d)

theorem semiPort_inj : Function.Injective R.semiPort := by
  intro x y h
  have hE := R.faceStep.injective h
  have hE' := (reverseDart (G := G)).injective hE
  have hN := R.next.injective hE'
  have hN' := (reverseDart (G := G)).injective hN
  exact R.next.injective hN'

variable [Fintype V] [DecidableRel G.Adj]

theorem semireceiver_face_spec {d : G.Dart} {f : R.Face}
    (h : R.semireceiver d = Sum.inr f) :
    G.degree (R.spoke d).snd = 3 ∧ R.faceDartClass (R.semiReceiverDart d) = f := by
  unfold semireceiver at h
  split at h
  · next hCube => exact ⟨hCube, Sum.inr.inj h⟩
  · cases h

theorem actual_semi_port_sides_hex (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hC : R.IsCubicFace d) (hMin : ∀ v, 3 ≤ G.degree v)
    (hHex : ∀ j : Fin 5, R.faceSize (R.pentagonDart d j).symm = 6)
    (hCube : G.degree (R.spoke d).snd = 3) :
    R.faceSize (R.semiPort d).symm = 6 ∧ R.faceSize (R.semiReceiverDart d).symm = 6 := by
  let B := R.spokedFamily hR d hD hC (fun _ => R.faceSize_at_least_three _ hMin)
  let e₄ := R.pentagonDart d 4
  let s := R.spoke d
  let b := R.next s.symm
  let c := R.next b
  have hc : R.semiPort d = c := rfl
  have hb : (R.semiReceiverDart d).symm = b := SimpleGraph.Dart.symm_symm _
  have hP : Function.minimalPeriod (⇑R.next) s.symm = 3 := (R.next_period_eq_degree _).trans hCube
  have hT : R.faceStep c.symm = s.symm := by
    have ht := Function.isPeriodicPt_minimalPeriod (⇑R.next) s.symm
    rw [hP] at ht
    exact ht
  have he₄ : R.faceStep e₄ = d := (R.pentagonDart_step d hD 4).symm
  have h₀ : R.faceStep.SameCycle d.symm b := R.faceDart_sameCycle 2 d.symm
  have h₄ : R.faceStep.SameCycle e₄.symm s.symm := by
    have hh := (B 4).next_spoke_face
    change R.faceStep.SameCycle e₄.symm (R.spoke (R.faceStep e₄)).symm at hh
    rwa [he₄] at hh
  have h₄' : R.faceStep.SameCycle c.symm s.symm := hT ▸ R.faceDart_sameCycle 1 c.symm
  rw [hc, hb]
  exact ⟨(R.faceSize_sameCycle (h₄'.trans h₄.symm)).trans (hHex 4),
    (R.faceSize_sameCycle h₀).symm.trans (hHex 0)⟩

theorem direct_semi_ports_bound (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G) (f : R.Face) :
    2 * (R.incomingDirect f).card + (R.incomingSemi (Sum.inr f)).card ≤ R.classFaceLength f := by
  classical
  let D := R.incomingDirect f
  let S := R.incomingSemi (Sum.inr f)
  have hD (x : G.Dart) (hx : x ∈ D) := (R.mem_incomingDirect f x).1 hx
  have hS (x : G.Dart) (hx : x ∈ S) := (R.mem_incomingSemi (Sum.inr f) x).1 hx
  have hSide (x : G.Dart) (hx : x ∈ S) :
      R.faceSize (R.semiPort x).symm = 6 ∧ R.faceSize (R.semiReceiverDart x).symm = 6 := by
    have hSem := hS x hx
    have hDg := (R.semireceiver_face_spec hSem.2).1
    have hP : R.faceSize x = 5 := hSem.1.1.1
    have hC := (R.classCubic_iff_isCubicFace (f := R.faceDartClass x) rfl).1 hSem.1.1.2
    exact R.actual_semi_port_sides_hex hR x hP hC hMin
      (R.no_large_neighbors_all_hex hR x hP hMin hNo3 hShort hSem.1.2) hDg
  rw [← R.faceDarts_card f]
  refine two_plus_one_port_count D S (R.faceDarts f) SimpleGraph.Dart.symm
    (fun x => R.faceStep x.symm) R.semiPort ?_ ?_ ?_ (reverseDart (G := G)).injective.injOn
    (R.faceStep.injective.comp (reverseDart (G := G)).injective).injOn R.semiPort_inj.injOn ?_ ?_ ?_
  · intro x hx
    exact (R.mem_faceDarts f _).2 (hD x hx).2
  · intro x hx
    have hSame := R.faceDart_sameCycle 1 x.symm
    exact (R.mem_faceDarts f _).2 ((R.faceDartClass_eq_iff.2 hSame.symm).trans (hD x hx).2)
  · intro x hx
    have hs := (R.semireceiver_face_spec (hS x hx).2).2
    have hSame := R.faceDart_sameCycle 1 (R.semiReceiverDart x)
    exact (R.mem_faceDarts f _).2 ((R.faceDartClass_eq_iff.2 hSame.symm).trans hs)
  · intro x hx y hy hEq
    by_cases hxy : x = y
    · subst y
      exact x.adj.ne (by simpa only [R.faceStep_fst, dart_symm_tail, dart_symm_head] using
        (congrArg (fun a : G.Dart => a.fst) hEq).symm)
    have hxD := hD x hx
    have hyD := hD y hy
    have hSame : R.faceStep.SameCycle x.symm y.symm :=
      R.faceDartClass_eq_iff.1 (hxD.2.trans hyD.2.symm)
    have hO := R.distinct_boundary_edges_have_distinct_opposite_faces hR
      (e := x.symm) (f := y.symm) (by have := hxD.1.2; omega) hSame
      (fun hh => hxy ((reverseDart (G := G)).injective hh))
    simp only [SimpleGraph.Dart.symm_symm] at hO
    have hP : R.faceSize x = 5 := hxD.1.1.1
    have hQ : R.faceSize y = 5 := hyD.1.1.1
    have hC := (R.classCubic_iff_isCubicFace (f := R.faceDartClass x) rfl).1 hxD.1.1.2
    have hY : y.fst = x.snd := (R.faceStep_fst y.symm).symm.trans
      (congrArg (fun a : G.Dart => a.fst) hEq.symm)
    exact R.clean_pentagon_avoids_other_pentagon hR (fun h => hShort (Or.inr (Or.inl h)))
      hP hQ hC hO x.snd (R.faceContains_dart_head x) ⟨y, Equiv.Perm.SameCycle.refl _ _, hY⟩
  · intro x hx y hy hEq
    have hX : R.faceSize x = 5 := (hD x hx).1.1.1
    have hY := (hSide y hy).1
    rw [← hEq, SimpleGraph.Dart.symm_symm] at hY
    omega
  · intro x hx y hy hEq
    change R.faceStep x.symm = R.faceStep (R.semiReceiverDart y) at hEq
    have hE := R.faceStep.injective hEq
    have hX : R.faceSize x = 5 := (hD x hx).1.1.1
    have hY := (hSide y hy).2
    rw [← hE, SimpleGraph.Dart.symm_symm] at hY
    omega

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
