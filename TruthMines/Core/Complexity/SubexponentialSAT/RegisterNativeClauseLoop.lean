module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClause

/-! The actual canonical encoding of one native input clause, using
the verified dense labels and the full occurrence table. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClause

open FiniteStackTM2.Structured RegisterOccurrenceSearch CookLevin Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure OuterData (r : Roles S) (a : Arrays A) (M : Registers S A) (B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) (j : Fin φ.length) : Prop where
  layout : RegisterOccurrenceSearch.Layout a M B
  records : NativeRecords a M φ d L
  bound : ∀ x : Fin 19, (∀ i : Fin 8, buildIndex i≠x) → M.scalar (r x)≤B
  clause : M.scalar (r 0)=j.val
  count : M.scalar (r 18)=(M.array (a 0)).length

theorem buildIndex_outside : ∀ j : Fin 8, j.val < 7 →
    (buildIndex j).val<2 ∨ 12 ≤ (buildIndex j).val := by decide
theorem buildIndex_ne0 : ∀ j : Fin 8, buildIndex j≠0 := by decide
theorem buildIndex_ne18 : ∀ j : Fin 8, buildIndex j≠18 := by decide

omit [DecidableEq A] in
theorem OuterData.set {r : Roles S} {a : Arrays A} {M : Registers S A} {B : ℕ}
    {φ : CNF} {d : ℕ} {L : Labeling φ d} {j : Fin φ.length}
    (h : OuterData r a M B φ d L j) (i : Fin 8) (v : ℕ) :
    OuterData r a (M.setScalar (buildRoles r i) v) B φ d L j := by
  constructor
  · exact h.layout.congr (fun _ => rfl)
  · exact h.records.congr (fun _ => rfl)
  · intro x hx
    rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (hx i).symm)]
    exact h.bound x hx
  · rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (buildIndex_ne0 i).symm),h.clause]
  · rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (buildIndex_ne18 i).symm)]
    exact h.count

omit [DecidableEq S] [DecidableEq A] in
theorem allBound {r : Roles S} {a : Arrays A} {M : Registers S A} {B : ℕ}
    {φ : CNF} {d : ℕ} {L : Labeling φ d} {j : Fin φ.length} {i : ℕ}
    (h : RegisterClauseBuild.BuildData (buildRoles r) M B (2*d) (L.indexedClause j) i)
    (hQ : OuterData r a M B φ d L j) : ∀ x : Fin 19, M.scalar (r x)≤B := by
  intro x
  by_cases hx : ∃ l : Fin 8, buildIndex l=x
  · obtain ⟨l,rfl⟩ := hx
    exact h.bound l
  · exact hQ.bound x (fun i hi => hx ⟨i,hi⟩)

omit [DecidableEq S] [DecidableEq A] in
theorem member_preservesBuild (r : Roles S) (a : Arrays A) (i : Fin 8) (hi : i.val < 7) :
    ¬ (member r a : RegCmd S A).writesScalar (buildRoles r i) := by
  apply member_writesScalar
  intro j hj hj'
  exact ne r (fun he => by
    have hv := congrArg Fin.val he
    rcases buildIndex_outside i hi with h|h <;> omega)

def construct (r : Roles S) (a : Arrays A) : RegCmd S A :=
  RegisterClauseBuild.build (buildRoles r) (member r a)

/-- End-to-end bounded-time code construction from the actual
occurrence table. The number of distinct literals is at most the
input width, not the number of occurrences in the whole formula. -/
theorem construct_exec (r : Roles S) (a : Arrays A) (k B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) (j : Fin φ.length)
    (hw : φ[j.val].length≤k) (hB : (clauseBase (2*d))^k≤B) (hmB : 2*d+2≤B)
    (M : Registers S A)
    (h : RegisterClauseBuild.BuildData (buildRoles r) M B (2*d) (L.indexedClause j) 1)
    (hQ : OuterData r a M B φ d L j)
    (hi : M.scalar (r 1)=1) (hr : M.scalar (r 12)=2*d) :
    ∃ N t, t ≤ (30*(B+3)+(500*(B+3)+3)*B+1+101*(B+3)*(B+3)+3)*(2*d)+1 ∧
      RegExec (construct r a) M N t ∧ (∀ i, N.scalar (r i)≤B) ∧
      NativeRecords a N φ d L ∧ RegisterOccurrenceSearch.Layout a N B ∧
      N.scalar (r 0)=j.val ∧ N.scalar (r 18)=(N.array (a 0)).length ∧
      N.scalar (r 14)=clauseCode k (L.indexedClause j) := by
  let c := L.indexedClause j
  have hc := (L.indexedClause_width j).trans hw
  have htest : ∀ i<2*d+1, ∀ M : Registers S A, RegisterClauseBuild.BuildData (buildRoles r) M B (2*d) c i →
      M.scalar (buildRoles r 0)=i → M.scalar (buildRoles r 1)=2*d+1-i → OuterData r a M B φ d L j →
      ∃ N t, t ≤ 30*(B+3)+(500*(B+3)+3)*B+1 ∧ RegExec (member r a) M N t ∧ OuterData r a N B φ d L j ∧
        N.scalar (buildRoles r 7)=(clauseMember c (i-1)).toNat := by
    intro i hi' M h1 hi hr hQ
    obtain ⟨N,t,ht,hN,hNB,ha,hmem⟩ := member_exec r a B M hQ.layout (allBound h1 hQ) (by omega) hQ.count
    have hsource (x : Fin 19) (hx : x.val<2 ∨ 12 ≤ x.val) : N.scalar (r x)=M.scalar (r x) :=
      hN.scalar_preserved _ (member_writesScalar r a _ (fun l hl hl' => ne r (fun he => by
        have hv := congrArg Fin.val he; rcases hx with hx|hx <;> omega)))
    have hQ' : OuterData r a N B φ d L j :=
      ⟨hQ.layout.congr ha,hQ.records.congr ha,fun x _ => hNB x,
        (hsource 0 (by decide)).trans hQ.clause,by rw [hsource 18 (by decide),ha,hQ.count]⟩
    refine ⟨N,t,ht,hN,hQ',?_⟩
    have hi0 := h1.idx_pos
    have hlt : i-1 < 2*d := by omega
    let x : Fin (2*d) := ⟨i-1,hlt⟩
    have hie : x.val+1=i := by dsimp [x]; omega
    have hidx : M.scalar (r 1)=i := hi
    change N.scalar (r 11) = _
    have hh : N.scalar (r 11)=(if foundPrefix a M j.val (x.val+1) (M.array (a 0)).length then 1 else 0) := by
      simpa only [hidx,hQ.clause,hie] using hmem
    rw [hh]
    have he := hQ.records.found_iff j x
    simp only [clauseMember,dite_eq_left hlt]
    by_cases hp : x∈L.indexedClause j
    · have hfound := he.mpr hp
      rw [hie] at hfound
      simp [hfound,hp,c,x,hie]
    · have hfound : ¬foundPrefix a M j.val (x.val+1) (M.array (a 0)).length := fun h => hp (he.mp h)
      rw [hie] at hfound
      simp [hfound,hp,c,x,hie]
  obtain ⟨N,t,ht,hN,hD,hQ',hc'⟩ := RegisterClauseBuild.build_exec (buildRoles r) (member r a)
    (2*d) k B _ c hc hB hmB (fun M => OuterData r a M B φ d L j)
    (fun M i v h => h.set i v) (member_preservesBuild r a) htest M h hi hr hQ
  exact ⟨N,t,ht,hN,allBound hD hQ',hQ'.records,hQ'.layout,hQ'.clause,hQ'.count,hc'⟩

omit [DecidableEq S] [DecidableEq A] in
theorem construct_writesScalar (r : Roles S) (a : Arrays A) (x : S)
    (h : ∀ i : Fin 19, 1 ≤ i.val → i.val < 18 → r i≠x) :
    ¬ (construct r a : RegCmd S A).writesScalar x := by
  have hm := member_writesScalar r a x (fun i h2 h12 => h i (by omega) (by omega))
  have ha := RegisterClauseBuild.appendIf_writesScalar (A := A) (buildRoles r) x
    (h 14 (by decide) (by decide)) (h 15 (by decide) (by decide))
    (h 16 (by decide) (by decide)) (h 17 (by decide) (by decide))
  have h1 : r (buildIndex 0)≠x := h 1 (by decide) (by decide)
  have h12 : r (buildIndex 1)≠x := h 12 (by decide) (by decide)
  simp [construct,RegisterClauseBuild.build,forRange,RegCmd.writesScalar,hm,ha,h1,h12]

omit [DecidableEq S] [DecidableEq A] in
theorem construct_writesArray (r : Roles S) (a : Arrays A) (x : A) :
    ¬ (construct r a : RegCmd S A).writesArray x := by
  simp [construct,RegisterClauseBuild.build,forRange,RegCmd.writesArray,member_writesArray,
    RegisterClauseBuild.appendIf_writesArray]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClause
