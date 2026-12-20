module

public import TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurfaceAllowedReceivers

/-!
# Routing discharging by individual darts

The two dart-valued transfer types can be counted at either end. The
source is the pentagon containing the dart. Direct transfers end on the
other side of the dart; unit transfers end at the far end of its spoke.
-/

@[expose] public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

open scoped BigOperators

noncomputable def routeTotal {T I : Type*} (s : Finset T) (dest : T → I) (amount : T → ℤ) (i : I) : ℤ := by
  classical
  exact ∑ d ∈ s, if dest d = i then amount d else 0

theorem sum_routeTotal {T I : Type*} [Fintype I] (s : Finset T)
    (dest : T → I) (amount : T → ℤ) :
    (∑ i, routeTotal s dest amount i) = ∑ d ∈ s, amount d := by
  classical
  unfold routeTotal
  rw [Finset.sum_comm]
  simp

theorem routeTotal_eq_filter {T I : Type*} [DecidableEq I] (s : Finset T) (dest : T → I)
    (amount : T → ℤ) (i : I) :
    routeTotal s dest amount i = ∑ d ∈ s.filter (fun d => dest d = i), amount d := by
  classical
  rw [Finset.sum_filter, routeTotal]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : dest d = i <;> simp [hd]

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

def IsCleanPentagon (f : R.Face) : Prop := R.classFaceLength f = 5 ∧ R.ClassCubic f

def IsDirectDart (d : G.Dart) : Prop :=
  R.IsCleanPentagon (R.faceDartClass d) ∧ 7 ≤ R.faceSize d.symm

def IsSemiDart (d : G.Dart) : Prop :=
  R.IsCleanPentagon (R.faceDartClass d) ∧ (R.faceLongDarts (R.faceDartClass d)).card = 0

noncomputable def directDarts : Finset G.Dart := by
  classical
  exact Finset.univ.filter R.IsDirectDart

noncomputable def semiDarts : Finset G.Dart := by
  classical
  exact Finset.univ.filter R.IsSemiDart

theorem mem_directDarts (d : G.Dart) : d ∈ R.directDarts ↔ R.IsDirectDart d := by
  classical
  simp [directDarts]

theorem mem_semiDarts (d : G.Dart) : d ∈ R.semiDarts ↔ R.IsSemiDart d := by
  classical
  simp [semiDarts]

noncomputable def directValue (d : G.Dart) : ℤ :=
  if (R.faceLongDarts (R.faceDartClass d)).card = 1 then 4 else 2

noncomputable def directSend (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.directDarts (fun d => Sum.inr (R.faceDartClass d)) R.directValue a

noncomputable def directGet (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.directDarts (fun d => Sum.inr (R.faceDartClass d.symm)) R.directValue a

noncomputable def semiSend (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.semiDarts (fun d => Sum.inr (R.faceDartClass d)) (fun _ => 1) a

noncomputable def semiGet (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.semiDarts R.semireceiver (fun _ => 1) a

noncomputable def incomingDirect (f : R.Face) : Finset G.Dart := by
  classical
  exact R.directDarts.filter (fun d => R.faceDartClass d.symm = f)

noncomputable def incomingSemi (a : V ⊕ R.Face) : Finset G.Dart := by
  classical
  exact R.semiDarts.filter (fun d => R.semireceiver d = a)

theorem mem_incomingDirect (f : R.Face) (d : G.Dart) :
    d ∈ R.incomingDirect f ↔ R.IsDirectDart d ∧ R.faceDartClass d.symm = f := by
  classical
  simp [incomingDirect, R.mem_directDarts]

theorem mem_incomingSemi (a : V ⊕ R.Face) (d : G.Dart) :
    d ∈ R.incomingSemi a ↔ R.IsSemiDart d ∧ R.semireceiver d = a := by
  classical
  simp [incomingSemi, R.mem_semiDarts]

theorem directGet_eq_sum (f : R.Face) :
    R.directGet (Sum.inr f) = ∑ d ∈ R.incomingDirect f, R.directValue d := by
  classical
  unfold directGet
  rw [routeTotal_eq_filter]
  simp [incomingDirect]

theorem semiGet_eq_card (a : V ⊕ R.Face) : R.semiGet a = (R.incomingSemi a).card := by
  classical
  unfold semiGet
  rw [routeTotal_eq_filter]
  simp [incomingSemi]

theorem directGet_vertex_zero (v : V) : R.directGet (Sum.inl v) = 0 := by
  classical
  simp [directGet, routeTotal]

theorem directSend_vertex_zero (v : V) : R.directSend (Sum.inl v) = 0 := by
  classical
  simp [directSend, routeTotal]

theorem semiSend_vertex_zero (v : V) : R.semiSend (Sum.inl v) = 0 := by
  classical
  simp [semiSend, routeTotal]

theorem semiGet_vertex_zero_of_cubic (v : V) (hv : G.degree v = 3) : R.semiGet (Sum.inl v) = 0 := by
  classical
  rw [R.semiGet_eq_card]
  have h : R.incomingSemi (Sum.inl v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro d hd
    have hh := (R.mem_incomingSemi (Sum.inl v) d).1 hd
    have hTo := hh.2
    unfold semireceiver at hTo
    split at hTo
    · cases hTo
    · next hn =>
      have he := Sum.inl.inj hTo
      exact hn ((congrArg (fun a : V => G.degree a) he).trans hv)
  simp [h]

theorem directSend_face (f : R.Face) (hf : R.IsCleanPentagon f) :
    R.directSend (Sum.inr f) =
      (R.faceLongDarts f).card * (if (R.faceLongDarts f).card = 1 then 4 else 2) := by
  classical
  unfold directSend
  rw [routeTotal_eq_filter]
  have hEq : R.directDarts.filter (fun d => (Sum.inr (R.faceDartClass d) : V ⊕ R.Face) = Sum.inr f) =
      R.faceLongDarts f := by
    ext d
    simp only [Finset.mem_filter, R.mem_directDarts, R.mem_faceLongDarts, Sum.inr.injEq, IsDirectDart]
    constructor
    · rintro ⟨⟨_, hA⟩, hB⟩
      exact ⟨hB, hA⟩
    · rintro ⟨hA, hB⟩
      exact ⟨⟨hA.symm ▸ hf, hB⟩, hA⟩
  rw [hEq]
  calc
    _ = ∑ _d ∈ R.faceLongDarts f, (if (R.faceLongDarts f).card = 1 then (4 : ℤ) else 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold directValue
      rw [(R.mem_faceLongDarts f d).1 hd |>.1]
    _ = _ := by simp [nsmul_eq_mul]

theorem semiSend_face (f : R.Face) (hf : R.IsCleanPentagon f) :
    R.semiSend (Sum.inr f) = if (R.faceLongDarts f).card = 0 then 5 else 0 := by
  classical
  unfold semiSend
  rw [routeTotal_eq_filter]
  by_cases h0 : (R.faceLongDarts f).card = 0
  · have hEq : R.semiDarts.filter (fun d => (Sum.inr (R.faceDartClass d) : V ⊕ R.Face) = Sum.inr f) =
        R.faceDarts f := by
      ext d
      simp only [Finset.mem_filter, R.mem_semiDarts, R.mem_faceDarts, IsSemiDart, Sum.inr.injEq]
      constructor
      · exact And.right
      · intro he
        exact ⟨he.symm ▸ ⟨hf, h0⟩, he⟩
    rw [hEq]
    simp [R.faceDarts_card, hf.1, h0]
  · have hEq : R.semiDarts.filter (fun d => (Sum.inr (R.faceDartClass d) : V ⊕ R.Face) = Sum.inr f) =
        ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro d hd
      simp only [Finset.mem_filter, R.mem_semiDarts, IsSemiDart, Sum.inr.injEq] at hd
      exact h0 (hd.2 ▸ hd.1.2)
    rw [hEq]
    simp [h0]

theorem nonclean_face_sends_zero (f : R.Face) (hf : ¬ R.IsCleanPentagon f) :
    R.directSend (Sum.inr f) = 0 ∧ R.semiSend (Sum.inr f) = 0 := by
  classical
  unfold directSend semiSend
  rw [routeTotal_eq_filter, routeTotal_eq_filter]
  have h1 : R.directDarts.filter (fun d => (Sum.inr (R.faceDartClass d) : V ⊕ R.Face) = Sum.inr f) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro d hd
    simp only [Finset.mem_filter, R.mem_directDarts, IsDirectDart, Sum.inr.injEq] at hd
    exact hf (hd.2 ▸ hd.1.1)
  have h2 : R.semiDarts.filter (fun d => (Sum.inr (R.faceDartClass d) : V ⊕ R.Face) = Sum.inr f) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro d hd
    simp only [Finset.mem_filter, R.mem_semiDarts, IsSemiDart, Sum.inr.injEq] at hd
    exact hf (hd.2 ▸ hd.1.1)
  rw [h1, h2]
  simp

noncomputable def dartFinalCharge [DecidableEq V] (a : V ⊕ R.Face) : ℤ :=
  R.surfaceCharge a - R.directSend a - R.semiSend a + R.directGet a + R.semiGet a

theorem sum_dartFinalCharge [DecidableEq V] [Fintype R.Face] :
    (∑ a, R.dartFinalCharge a) = 24 * R.eulerCharacteristic := by
  classical
  simp only [dartFinalCharge, Finset.sum_add_distrib, Finset.sum_sub_distrib, R.sum_surfaceCharge,
    directSend, directGet, semiSend, semiGet, sum_routeTotal]
  omega

end CyclicNeighbors
end TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface
