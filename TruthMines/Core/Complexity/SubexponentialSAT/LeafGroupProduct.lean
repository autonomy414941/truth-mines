module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafGroupStep

/-! Full native group-factor product at one actual assignment and
measurement word. The loop is rectangular, while the product it
computes is precisely the original finite incidence family product. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

noncomputable def groupPrefix {d k Q g b R : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    (p i : ℕ) : Polynomial (ZMod p) :=
  ∏ c∈prefixSlots ((clauseBase (2*d))^k) i,groupFactor G p c

def groupLoop (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  BoundedLanguage.Expression.forRange clause factorRem one (groupStep Q g R t E)

structure GroupLoopFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠clause→s≠factorRem→s≠groupSelected→s≠constIndex→s≠constRem→s≠slot→s≠slotRem→
    s≠selected→s≠scalePower→s∉LiteralPolynomialMachine.changed literalRoles→
    (∀ j : Fin 12,mulRoles j≠s)→s≠affineIndex→s≠affineRem→s≠affineFlag→N.scalar s=M.scalar s
  array : ∀ a,a≠shifted→a≠literal→a≠clauseProduct→a≠polyScratch→a≠clauseValue→a≠groupProduct→N.array a=M.array a

theorem groupLoop_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (M : Registers Scalar Buffer)
    (h : GroupProductState C G p J B 1 M) (hI : M.scalar clause=0) (hR : M.scalar factorRem=(clauseBase (2*d))^k) :
    let K := (clauseBase (2*d))^k*(2*d)
    let F := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤(groupStepCost Q g R G.t.val E K J+9)*F+1 ∧
      Run B (groupLoop Q g R G.t.val E) M N u ∧
      GroupProductState C G p J B (ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R G.t G.U G.a G.x G.y) N ∧
      GroupLoopFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let F := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    GroupProductState C G p J B (groupPrefix G p i) N ∧ GroupLoopFrame M N
  have hFB : F≤B := by simpa only [F,←hR] using h.input.bounded.scalar factorRem
  have hStart : I 0 M := ⟨by simpa [groupPrefix,prefixSlots_zero] using h,⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩⟩
  have hBody : ∀ i < F,∀ V : Registers Scalar Buffer,
      V.scalar clause=i → V.scalar factorRem=F-i → V.scalar one=1 →
      BoundedLanguage.Bounded B V → I i V →
      ∃ N u,u≤groupStepCost Q g R G.t.val E K J ∧ Run B (groupStep Q g R G.t.val E) V N u ∧
        N.scalar clause=i ∧ N.scalar factorRem=F-i ∧ N.scalar one=1 ∧
        I (i+1) ((N.setScalar clause (i+1)).setScalar factorRem (F-(i+1))) := by
    intro i hi V hVi hVr _ _ hVI
    obtain ⟨N,u,hu,hN,hC,hF'⟩ := groupStep_run C G _ V ⟨i,hi⟩ hVI.1 hVi
    have hC' : GroupProductState C G p J B (groupPrefix G p (i+1)) N := by
      unfold groupPrefix
      rw [prefixProduct_succ hi]
      exact hC
    let W := (N.setScalar clause (i+1)).setScalar factorRem (F-(i+1))
    have hWI := hC'.input.reframe ((hC'.input.bounded.setScalar clause _ (by omega)).setScalar factorRem _ (by omega))
      ((static_set (i+1) (by decide : clause∉sourceScalars)).trans (static_set (F-(i+1)) (by decide)))
    have hNC := (hF'.scalar clause (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVi
    have hNR := (hF'.scalar factorRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVr
    refine ⟨N,u,hu,hN,hNC,hNR,hC'.input.one',⟨⟨hWI,hC'.family',hC'.acc,fun a ha => (hC'.scratch a ha).reframe rfl⟩,?_⟩⟩
    refine ⟨?_,fun a h1 h2 h3 h4 h5 h6 => (hF'.array a h1 h2 h3 h4 h5 h6).trans (hVI.2.array a h1 h2 h3 h4 h5 h6)⟩
    intro s hc hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    change W.scalar s=M.scalar s
    dsimp only [W]
    rw [Registers.scalar_set_ne _ hr,Registers.scalar_set_ne _ hc,hF'.scalar s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12]
    exact hVI.2.scalar s hc hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨N,u,hu,hN,_,_,_,hNI⟩ := forRange_run clause factorRem one (by decide) (by decide) (by decide)
    (groupStep Q g R G.t.val E) B F (groupStepCost Q g R G.t.val E K J) hFB I hBody M 0 (Nat.zero_le _)
    hI (by simpa using hR) h.input.one' h.input.bounded hStart
  refine ⟨N,u,hu,hN,?_,hNI.2⟩
  simpa only [groupPrefix,F,prefixSlots_full,groupFactor_prod] using hNI.1

def groupSetup : List (Scalar×Expr Scalar Buffer) := [(clause,.constant 0),(factorRem,.reg factorCount)]
def groupCompute (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (constantFill groupProduct one) (.seq (setMany groupSetup) (groupLoop Q g R t E))

def groupCost (Q g R t E K F J : ℕ) : ℕ :=
  constantCost one J+setManyCost groupSetup+(groupStepCost Q g R t E K J+9)*F+1

theorem groupCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (M : Registers Scalar Buffer) (h : InputData C G p J B M)
    (hFam : FamilyBits k (indexedFamily C.G) (M.array family))
    (hScratch : ∀ a∈groupScratch,ReadyBuffer p J M a) (hAcc : (M.array groupProduct).length=J) :
    let K := (clauseBase (2*d))^k*(2*d)
    let F := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤groupCost Q g R G.t.val E K F J ∧ Run B (groupCompute Q g R G.t.val E) M N u ∧
      GroupProductState C G p J B (ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R G.t G.U G.a G.x G.y) N ∧
      GroupLoopFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let F := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  have hOneVal : (1 : ZMod p).val=1 := by
    have hp := (Fact.out : p.Prime).one_lt
    simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := constantFill_run groupProduct one (1 : ZMod p) M h.bounded h.length h.one'
    (h.one'.trans hOneVal.symm) hAcc (by decide) (by decide)
  have hVI := h.reframe hVb (constant_source hVF (sourceArray_ne (by decide)))
  let W := (V.setScalar clause 0).setScalar factorRem F
  have hSetup : setManyGood B groupSetup V := by
    change 0≤B ∧ (V.setScalar clause 0).scalar factorCount≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : factorCount≠clause)]
    exact ⟨Nat.zero_le _,hVb.scalar _,trivial⟩
  have hW : Run B (setMany groupSetup) V W (setManyCost groupSetup) := by
    simpa only [W,groupSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : factorCount≠clause),hVI.factors,F] using
      setMany_run groupSetup V B hSetup
  have hWI := hVI.reframe (hW.bounded hVb) ((static_set 0 (by decide : clause∉sourceScalars)).trans
    (static_set F (by decide : factorRem∉sourceScalars)))
  have hWF (s : Scalar) (h1 : s≠clause) (h2 : s≠factorRem) : W.scalar s=V.scalar s := by
    simp [W,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hWStart : GroupProductState C G p J B 1 W := by
    refine ⟨hWI,?_,?_,?_⟩
    · change FamilyBits k (indexedFamily C.G) (V.array family)
      rwa [hVF.array _ (by decide)]
    · change Coeffs J (1 : Polynomial (ZMod p)) (V.array groupProduct)
      simpa using hVA
    · intro a ha
      have hne : a≠groupProduct := by
        simp only [groupScratch,scratchBuffers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with (rfl|rfl|rfl)|(rfl|rfl) <;> decide
      exact (hScratch a ha).reframe (hVF.array a hne)
  obtain ⟨N,u,hu,hN,hNC,hNF⟩ := groupLoop_run C G W hWStart
    (by simp [W,Registers.scalar_set_ne _ (by decide : clause≠factorRem)]) (by simp [W,F])
  refine ⟨N,t+(setManyCost groupSetup+u),?_,Run.seq hV (Run.seq hW hN),hNC,?_⟩
  · unfold groupCost; omega
  · refine ⟨?_,?_⟩
    · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      rw [hNF.scalar s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14,hWF s h1 h2,hVF.scalar s h4 h5]
    · intro a h1 h2 h3 h4 h5 h6
      rw [hNF.array a h1 h2 h3 h4 h5 h6]
      exact hVF.array a h6

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
