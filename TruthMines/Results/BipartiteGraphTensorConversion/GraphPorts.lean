module

public import TruthMines.Results.BipartiteGraphTensorConversion.Statement
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! A common endpoint indexing for the three actual graph tensors. It is
internal to the proof and is linked by coefficient equality to Statement. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BipartiteGraphTensorConversion

abbrev Party := BipartiteParty 3
abbrev HalfEdge (P : Party → Type) := Σ w, P w

def partyRank : Party → ℕ
  | .inl i => i.val
  | .inr j => 3 + j.val

theorem partyRank_injective : Function.Injective partyRank := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j => simp only [partyRank] at h; omega
  | inr i =>
    cases b with
    | inl j => simp only [partyRank] at h; omega
    | inr j => exact congrArg Sum.inr (Fin.ext (by simp only [partyRank] at h; omega))

/-- Every port has its actual partner at another party. -/
structure PortMatching (P : Party → Type) where
  mate : HalfEdge P → HalfEdge P
  involutive : Function.Involutive mate
  different : ∀ h, (mate h).1 ≠ h.1

namespace PortMatching

variable {P : Party → Type} (G : PortMatching P)

abbrev Edge := {h : HalfEdge P // partyRank h.1 < partyRank (G.mate h).1}

/-- True chooses the other endpoint, false the lower-index endpoint. -/
def endpoint (e : G.Edge) (b : Bool) : HalfEdge P := if b then G.mate e.val else e.val

private theorem mate_order (h : HalfEdge P) :
    partyRank h.1 ≠ partyRank (G.mate h).1 :=
  fun g => G.different h (partyRank_injective g).symm

/-- Canonical enumeration of the two ends of every independent edge. -/
def endpointEquiv : G.Edge × Bool ≃ HalfEdge P where
  toFun x := G.endpoint x.1 x.2
  invFun h := if hh : partyRank h.1 < partyRank (G.mate h).1 then (⟨h,hh⟩,false)
    else (⟨G.mate h, by rw [G.involutive]; exact lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm (G.mate_order h))⟩,true)
  left_inv := by
    rintro ⟨⟨h,hh⟩,b⟩
    cases b
    · simp [endpoint,hh]
    · have hn : ¬ partyRank (G.mate h).1 < partyRank (G.mate (G.mate h)).1 := by
        rw [G.involutive]; exact not_lt_of_ge hh.le
      simp [endpoint,hn,G.involutive h]
  right_inv := by
    intro h
    dsimp only
    split_ifs
    · simp [endpoint]
    · simp [endpoint,G.involutive h]

@[simp] theorem endpoint_false (e : G.Edge) : G.endpoint e false = e.val := rfl
@[simp] theorem endpoint_true (e : G.Edge) : G.endpoint e true = G.mate e.val := rfl

theorem mate_endpoint (e : G.Edge) (b : Bool) :
    G.mate (G.endpoint e b) = G.endpoint e (!b) := by
  cases b <;> simp [G.involutive e.val]

theorem endpoint_party_ne (e : G.Edge) : (G.endpoint e false).1 ≠ (G.endpoint e true).1 :=
  (G.different e.val).symm

/-- A global port assignment read at one actual half-edge. -/
abbrev read {A : Type*} (z : ∀ w, P w → A) (h : HalfEdge P) : A := z h.1 h.2

/-- All ports match their partner, equivalently once per unoriented edge. -/
theorem matching_iff_edges {A : Type*} (z : ∀ w, P w → A) :
    (∀ h, read z h = read z (G.mate h)) ↔
      ∀ e : G.Edge, read z (G.endpoint e false) = read z (G.endpoint e true) := by
  constructor
  · intro h e; exact h e.val
  · intro h a
    obtain ⟨⟨e,b⟩,he⟩ := G.endpointEquiv.surjective a
    have he' : G.endpoint e b = a := he
    rw [← he', G.mate_endpoint]
    cases b
    · exact h e
    · exact (h e).symm

def tensor (K : Type*) [Zero K] [One K] (q : ℕ) : (∀ w, P w → ZMod q) → K := by
  classical
  exact fun z => if ∀ h, read z h = read z (G.mate h) then 1 else 0

def copyHalfEdge (N : ℕ) : HalfEdge (fun w => Fin N × P w) ≃ Fin N × HalfEdge P where
  toFun h := (h.2.1,⟨h.1,h.2.2⟩)
  invFun h := ⟨h.2.1,(h.1,h.2.2)⟩
  left_inv := by rintro ⟨w,n,e⟩; rfl
  right_inv := by rintro ⟨n,w,e⟩; rfl

def copies (N : ℕ) : PortMatching (fun w => Fin N × P w) where
  mate h := (copyHalfEdge N).symm ((copyHalfEdge N h).1, G.mate (copyHalfEdge N h).2)
  involutive h := by
    simp only [Equiv.apply_symm_apply, G.involutive ((copyHalfEdge N h).2), Prod.mk.eta, Equiv.symm_apply_apply]
  different h := G.different (copyHalfEdge N h).2

def copyAssignmentEquiv {A : Type*} (N : ℕ) :
    (∀ w, Fin N → P w → A) ≃ (∀ w, (Fin N × P w) → A) where
  toFun z w a := z w a.1 a.2
  invFun z w n e := z w (n,e)
  left_inv := by intro z; rfl
  right_inv := by intro z; funext w a; cases a; rfl

theorem tensor_copies (K : Type*) [CommSemiring K] (q N : ℕ)
    (z : ∀ w, Fin N → P w → ZMod q) :
    (G.copies N).tensor K q (copyAssignmentEquiv N z) = kroneckerPower (G.tensor K q) N z := by
  classical
  have h : (∀ h : HalfEdge (fun w => Fin N × P w),
      read (copyAssignmentEquiv N z) h = read (copyAssignmentEquiv N z) ((G.copies N).mate h)) ↔
      ∀ n : Fin N, ∀ h : HalfEdge P,
        read (fun w => z w n) h = read (fun w => z w n) (G.mate h) := by
    constructor
    · intro H n a
      exact H ⟨a.1,(n,a.2)⟩
    · rintro H ⟨w,n,e⟩
      exact H n ⟨w,e⟩
  simp only [tensor,kroneckerPower,h,Finset.prod_boole,Finset.mem_univ,true_implies]

end PortMatching

/-- The partner of a cross-part port. -/
def bipartiteMate : HalfEdge (fun _ => Fin 3) → HalfEdge (fun _ => Fin 3)
  | ⟨.inl i,j⟩ => ⟨.inr j,i⟩
  | ⟨.inr j,i⟩ => ⟨.inl i,j⟩

def bipartiteMatching : PortMatching (fun _ => Fin 3) where
  mate := bipartiteMate
  involutive := by rintro ⟨w,e⟩; cases w <;> rfl
  different := by rintro ⟨w,e⟩; cases w <;> simp [bipartiteMate]

/-- The partner of a same-part port. -/
def intraMate : HalfEdge (IntraPartEdge 3) → HalfEdge (IntraPartEdge 3)
  | ⟨.inl i,⟨j,h⟩⟩ => ⟨.inl j,⟨i,h.symm⟩⟩
  | ⟨.inr i,⟨j,h⟩⟩ => ⟨.inr j,⟨i,h.symm⟩⟩

def intraMatching : PortMatching (IntraPartEdge 3) where
  mate := intraMate
  involutive := by rintro ⟨w,e⟩; cases w <;> cases e <;> rfl
  different := by
    rintro ⟨w,e⟩
    cases w <;> obtain ⟨j,hj⟩ := e <;> simpa [intraMate] using hj

/-- The partner in the complete graph. -/
def completeMate : HalfEdge (CompleteEdge 3) → HalfEdge (CompleteEdge 3)
  | ⟨w,⟨v,h⟩⟩ => ⟨v,⟨w,h.symm⟩⟩

def completeMatching : PortMatching (CompleteEdge 3) where
  mate := completeMate
  involutive := by rintro ⟨w,v,h⟩; rfl
  different := by rintro ⟨w,v,h⟩; exact h

theorem bipartite_tensor_eq (K : Type*) [CommSemiring K] (q : ℕ) :
    bipartiteMatching.tensor K q = completeBipartiteTensor K 3 q := by
  funext z
  apply if_congr ?_ rfl rfl
  constructor
  · intro h i j
    exact h ⟨.inl i,j⟩
  · rintro h ⟨w,e⟩
    cases w with
    | inl i => exact h i e
    | inr j => exact (h e j).symm

theorem intra_tensor_eq (K : Type*) [CommSemiring K] (q : ℕ) :
    intraMatching.tensor K q = intraPartCliqueTensor K 3 q := by
  funext z
  apply if_congr ?_ rfl rfl
  constructor
  · intro h
    exact ⟨fun i j hij => h ⟨.inl i,⟨j,hij⟩⟩,fun i j hij => h ⟨.inr i,⟨j,hij⟩⟩⟩
  · rintro h ⟨w,e⟩
    cases w with
    | inl i => obtain ⟨j,hij⟩ := e; exact h.1 i j hij
    | inr i => obtain ⟨j,hij⟩ := e; exact h.2 i j hij

theorem complete_tensor_eq (K : Type*) [CommSemiring K] (q : ℕ) :
    completeMatching.tensor K q = completeGraphTensor K 3 q := by
  funext z
  apply if_congr ?_ rfl rfl
  constructor
  · intro h w v hv; exact h ⟨w,⟨v,hv⟩⟩
  · rintro h ⟨w,v,hv⟩; exact h w v hv

end TruthMines.Results.BipartiteGraphTensorConversion
