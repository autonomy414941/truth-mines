module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FrameTensorRecovery

/-! Recursive matrix-element form of coherent fault correction. An
arbitrary fixed input/output environment turns each physical child
subcircuit into a two-by-two effective matrix. The tensor recovery
is applied recursively, with arbitrary operators at bad nodes, and
no restriction on total number of bad leaves. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- The environment coordinates of an actual frame. Both input and
output environments exclude the retained root. -/
structure FrameEnvironment where
  input : ABNOut 9
  output : ABNOut 9
  input_zero_root : input 0=0
  output_zero_root : output 0=0

/-- A matrix element of the encoded/decoded physical frame, with
children represented by the effective two-by-two root matrices. -/
def frameTransferMatrix (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (E : FrameEnvironment) (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b a => (post*frameChildTensor A*pre)
    (frameRecoveredWord b+E.output) (frameRecoveredWord a+E.input)

theorem frameEraseRoot_recovered (b : Fin 2) (s : ABNOut 9) (hs : s 0=0) :
    frameEraseRoot (frameRecoveredWord b+s)=s :=
  ((frameRecoveredWord_add_eq_iff b s _ hs).1 rfl).2

/-- A clean parent with a single arbitrary child acts as the ideal
phase tensor an environment amplitude independent of the input bit. -/
theorem frameTransferMatrix_phase_good (z : Fin 2) (E : FrameEnvironment) (hE : E.input=0)
    (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 9 → ℂ) (i : Fin 9)
    (h : ∀ k≠i,A k=c k • frameIdealZ z) :
    ∃ q : ℂ, frameTransferMatrix frameEncoder frameDecoder E A=q • frameIdealZ z := by
  let R := (∏ k∈Finset.univ.erase i,c k) *
    frameChildSyndromeAmplitude i (A i*frameIdealZ z) E.output
  refine ⟨R,?_⟩
  ext b a
  unfold frameTransferMatrix
  rw [Matrix.of_apply,hE,add_zero]
  have hk := mulVec_outKet (frameDecoder*frameChildTensor A*frameEncoder)
    (frameRecoveredWord a)
  have hm := congrFun hk (frameRecoveredWord b+E.output)
  rw [←hm]
  change ((frameDecoder*frameChildTensor A*frameEncoder) *ᵥ
    abnBasisKet (frameRecoveredWord a)) (frameRecoveredWord b+E.output) = _
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,frameEncoder_ket,
    frameDecoder_childTensor_phase z a A c i h]
  have h0 : (frameRecoveredWord b+E.output) 0=b := by
    change frameRecoveredWord b 0+E.output 0=b
    rw [E.output_zero_root,add_zero]
    rfl
  have he : frameEraseRoot (frameRecoveredWord b+E.output)=E.output :=
    frameEraseRoot_recovered b _ E.output_zero_root
  have hs : frameEraseRoot E.output=E.output := by
    funext k
    by_cases hk : k=0
    · subst k; simp [frameEraseRoot,E.output_zero_root]
    · simp [frameEraseRoot,hk]
  unfold R frameChildSyndromeAmplitude
  simp only [he,hs,h0,Matrix.smul_apply,smul_eq_mul,frameIdealZ_apply]
  split_ifs <;> ring

universe u

/-- The actual environment-conditioned matrix elements assigned to each
physical subtree. Arbitrary matrices are permitted at faulty leaves
and arbitrary pre/post operations at faulty internal frames. -/
inductive CoherentRectangleData {Ω : Type u} : {r : ℕ} → FaultRectangle Ω 9 r → Type u
  | leaf (S : Finset Ω) (A : Matrix (Fin 2) (Fin 2) ℂ) : CoherentRectangleData (.leaf S)
  | node {r : ℕ} (S : Finset Ω) (C : Fin 9 → FaultRectangle Ω 9 r)
      (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ) (E : FrameEnvironment)
      (children : ∀ i, CoherentRectangleData (C i)) :
      CoherentRectangleData (.node S C)

/-- Root transfer after fixing all discarded coordinates of the
physical tree's input and output. -/
def CoherentRectangleData.transfer {Ω : Type*} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → CoherentRectangleData T →
      Matrix (Fin 2) (Fin 2) ℂ
  | _, _, .leaf _ A => A
  | _, _, .node _ _ pre post E children =>
    frameTransferMatrix pre post E (fun i => (children i).transfer)

/-- Exact local conditions to be checked by the physical circuit
decomposition. Clean leaves implement the phase; clean internal
frames have ideal pre/post gates and fresh zero ancillas. No
conditions are placed on a bad local frame's quantum evolution. -/
def CoherentRectangleData.localCompatible {Ω : Type*} (F : Ω → Prop) (z : Fin 2) :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → CoherentRectangleData T → Prop
  | _, _, .leaf S A => (¬∃ loc∈S,F loc) → ∃ c : ℂ, A=c • frameIdealZ z
  | _, _, .node S _ pre post E children =>
    ((¬∃ loc∈S,F loc) → pre=frameEncoder ∧ post=frameDecoder ∧ E.input=0) ∧
      ∀ i, (children i).localCompatible F z

/-- Fault-tolerance for every depth: a recursively good fault tree
implements the ideal phase on its logical root, independently of
the discarded input/output environment. -/
theorem CoherentRectangleData.transfer_good {Ω : Type*}
    (F : Ω → Prop) (z : Fin 2) {r : ℕ} {T : FaultRectangle Ω 9 r}
    (d : CoherentRectangleData T) (hc : d.localCompatible F z) (hg : ¬T.bad F) :
    ∃ c : ℂ, d.transfer=c • frameIdealZ z := by
  classical
  induction d with
  | leaf S A => exact hc hg
  | @node r S C pre post E children ih =>
    have hLocal : ¬∃ loc∈S,F loc := fun h => hg (Or.inl h)
    obtain ⟨rfl,rfl,hE⟩ := hc.1 hLocal
    have he : ∃ i : Fin 9, ∀ k≠i, ¬(C k).bad F := by
      by_cases hb : ∃ i,(C i).bad F
      · obtain ⟨i,hi⟩ := hb
        exact ⟨i,fun k hk hbad => hg (Or.inr ⟨k,i,hk,hbad,hi⟩)⟩
      · exact ⟨0,fun k _ hbad => hb ⟨k,hbad⟩⟩
    obtain ⟨i,hi⟩ := he
    have hs (k : Fin 9) (hk : k≠i) :
        ∃ c : ℂ, (children k).transfer=c • frameIdealZ z :=
      ih k (hc.2 k) (hi k hk)
    let c : Fin 9 → ℂ := fun k => if hk : k≠i then Classical.choose (hs k hk) else 0
    have hA (k : Fin 9) (hk : k≠i) :
        (children k).transfer=c k • frameIdealZ z := by
      unfold c
      rw [dite_eq_left hk]
      exact Classical.choose_spec (hs k hk)
    exact frameTransferMatrix_phase_good z E hE _ c i hA

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
