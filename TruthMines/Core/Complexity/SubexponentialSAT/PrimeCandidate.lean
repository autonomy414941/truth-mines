module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeTrial
public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeDetection

/-! For each trial candidate, run the actual modular counting program
only when it is prime. Preserve a success flag when a nonzero modular
count is found. The large scaled count below occurs only in the proof,
and is never represented on the machine tapes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

noncomputable def scaledLeafCount {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) : ℕ :=
  localScale (α:=Fin g) (Q:=Q) R ^ Fintype.card (LiteralIndex C.G) * countAssignments (familyIncidences C.G)

def candidateWitness (p z : ℕ) : Prop := p.Prime ∧ ¬p∣z

def primeCandidate (Q g R E D : ℕ) : Stmt Scalar Buffer :=
  .seq trialCompute (.ifNonzero (trialRoles 7)
    (.seq (primeValueCompute Q g R E D) (.ifNonzero interpAcc (.set primeFound (.constant 1)) .skip)) .skip)

noncomputable def primeCandidateCost {d k Q g b : ℕ} (C : Context d k Q g b) (R p J : ℕ) : ℕ :=
  trialCost p+primeValueCost C R p J+4

theorem primeValue_nonzero {d k Q g b R p J : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (hQ : Q<p) (hJ : 0<J) (hdeg : Fintype.card (LiteralIndex C.G)*(2*R)<Q*J) :
    (finiteResidueCount (familyIncidences C.G) C.L p R J).val≠0 ↔ ¬p∣scaledLeafCount C R := by
  rw [ne_eq, ZMod.val_eq_zero,finiteResidueCount_eq _ _ hQ.le R J hJ hdeg,
    ← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  rfl

structure CandidateResult {d k Q g b : ℕ} (C : Context d k Q g b) (R J B p : ℕ) (o : Bool)
    (M N : Registers Scalar Buffer) : Prop where
  raw : RawLeafData C R J B N
  frame : RawLeafFrame M N
  candidate : N.scalar modulus=p
  remaining : N.scalar primeRemaining=M.scalar primeRemaining
  found : N.scalar primeFound=(if candidateWitness p (scaledLeafCount C R) then 1 else o.toNat)

theorem primeCandidate_run {d k Q g b R p J B : ℕ} (C : Context d k Q g b)
    (M : Registers Scalar Buffer) (h : RawLeafData C R J B M) (hp : M.scalar modulus=p)
    (hB : (p+1)^2≤B) (hQ : Q<p) (h2 : 2≤p) (hJ : 0<J)
    (hdeg : Fintype.card (LiteralIndex C.G)*(2*R)<Q*J) (o : Bool)
    (hFound : M.scalar primeFound=o.toNat) :
    let E := (exceptionalModes (Fin g) Q R).card
    let D := localScale (α:=Fin g) (Q:=Q) R
    ∃ N u,u≤primeCandidateCost C R p J ∧ Run B (primeCandidate Q g R E D) M N u ∧
      CandidateResult C R J B p o M N := by
  obtain ⟨V,t,ht,hV,hVb,hVF,hFlag⟩ := trialCompute_run M h.bounded hp h.one' h2
  have hVD := h.reframe hVb hVF.raw
  have hVP : V.scalar modulus=p := (hVF.scalar _ (by decide)).trans hp
  have hVR := hVF.scalar primeRemaining (by decide)
  have hVFound := (hVF.scalar primeFound (by decide)).trans hFound
  by_cases hPrime : p.Prime
  · let _ : Fact p.Prime := ⟨hPrime⟩
    have hTrue : 0<V.scalar (trialRoles 7) := by simp [hFlag,hPrime]
    obtain ⟨W,v,hv,hW,hWD,hWF,hWP,hValue,hWS⟩ := primeValueCompute_run C V hVD hVP hB hQ hJ
    have hWR : W.scalar primeRemaining=M.scalar primeRemaining := (hWS _ (by decide)).trans hVR
    have hWFound : W.scalar primeFound=o.toNat := (hWS _ (by decide)).trans hVFound
    by_cases hNZ : W.scalar interpAcc≠0
    · have hWitness : candidateWitness p (scaledLeafCount C R) :=
        ⟨hPrime,(primeValue_nonzero C hQ hJ hdeg).mp (hValue ▸ hNZ)⟩
      let N := W.setScalar primeFound 1
      have hN : Run B (.set primeFound (.constant 1)) W N 2 :=
        Run.set W _ _ (by change 1≤B; have hh := hWD.bounded.scalar modulus; rw [hWP] at hh; omega)
      have hNF := rawSet (M:=W) 1 (by decide : primeFound∉rawScalars)
      refine ⟨N,t+(1+(v+(1+2))),by unfold primeCandidateCost; omega,
        Run.seq hV (Run.ifTrue hTrue (Run.seq hW (Run.ifTrue (Nat.pos_of_ne_zero hNZ) hN))),?_⟩
      exact ⟨hWD.reframe (hN.bounded hWD.bounded) hNF,hVF.raw.trans (hWF.trans hNF),
        (Registers.scalar_set_ne _ (by decide : modulus≠primeFound) _).trans hWP,
        (Registers.scalar_set_ne _ (by decide : primeRemaining≠primeFound) _).trans hWR,by simp [N,hWitness]⟩
    · have hZero : W.scalar interpAcc=0 := not_not.mp hNZ
      have hNo : ¬candidateWitness p (scaledLeafCount C R) := by
        intro hw
        exact hNZ (by rw [hValue]; exact (primeValue_nonzero C hQ hJ hdeg).mpr hw.2)
      exact ⟨W,t+(1+(v+(1+1))),by unfold primeCandidateCost; omega,
        Run.seq hV (Run.ifTrue hTrue (Run.seq hW (Run.ifFalse hZero (Run.skip W)))),
        ⟨hWD,hVF.raw.trans hWF,hWP,hWR,by simp [hWFound,hNo]⟩⟩
  · have hFalse : V.scalar (trialRoles 7)=0 := by simp [hFlag,hPrime]
    have hNo : ¬candidateWitness p (scaledLeafCount C R) := fun hw => hPrime hw.1
    exact ⟨V,t+(1+1),by unfold primeCandidateCost; omega,
      Run.seq hV (Run.ifFalse hFalse (Run.skip V)),
      ⟨hVD,hVF.raw,hVP,hVR,by simp [hVFound,hNo]⟩⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
