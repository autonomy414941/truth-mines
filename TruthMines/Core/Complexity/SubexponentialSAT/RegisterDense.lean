module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.SpanComparison
public import TruthMines.Core.Complexity.SubexponentialSAT.DenseRenaming

/-! Search earlier literal-name occurrences by exact binary span
comparison. No arithmetic interpretation of a variable name is used
by the register program. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense

open FiniteStackTM2.Structured
open FiniteStackTM2.Structured.RegisterSlice (span SpanData compareSpans)

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Outer occurrence, remaining occurrences, number of distinct names,
inner index, inner remaining, found marker, label, current start/len,
candidate start/len. -/
abbrev Roles (S : Type) := Fin 11 ↪ S
abbrev CompareRoles (S : Type) := RegisterSlice.Roles S
/-- Immutable token, start, length arrays, and mutable labels. -/
abbrev Arrays (A : Type) := Fin 4 ↪ A

def DisjointRoles (r : Roles S) (c : CompareRoles S) : Prop :=
  ∀ i j, r i ≠ c j

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 11} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 11}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

omit [DecidableEq S] [DecidableEq A] in
private theorem arr_ne (a : Arrays A) {i j : Fin 4} (h : i ≠ j) : a i ≠ a j :=
  fun he => h (a.injective he)

attribute [local simp] set_role_ne

def startAt (a : Arrays A) (M : Registers S A) (i : ℕ) : ℕ :=
  (M.array (a 1))[i]?.getD 0

def lengthAt (a : Arrays A) (M : Registers S A) (i : ℕ) : ℕ :=
  (M.array (a 2))[i]?.getD 0

def labelAt (a : Arrays A) (M : Registers S A) (i : ℕ) : ℕ :=
  (M.array (a 3))[i]?.getD 0

def nameAt (a : Arrays A) (M : Registers S A) (i : ℕ) : List ℕ :=
  span (M.array (a 0)) (startAt a M i) (lengthAt a M i)

structure Layout (a : Arrays A) (M : Registers S A) (B : ℕ) : Prop where
  size : ∀ k, (encodeCells (M.array (a k))).length ≤ B
  length : ∀ k, (M.array (a k)).length ≤ B
  values : ∀ k x, x ∈ M.array (a k) → x ≤ B
  lengths_eq : (M.array (a 2)).length = (M.array (a 1)).length
  labels_eq : (M.array (a 3)).length = (M.array (a 1)).length
  span_bound : ∀ i < (M.array (a 1)).length,
    startAt a M i+lengthAt a M i ≤ (M.array (a 0)).length

omit [DecidableEq S] [DecidableEq A] in
theorem Layout.congr_arrays {a : Arrays A} {M N : Registers S A} {B : ℕ}
    (h : Layout a M B) (he : ∀ x, N.array x = M.array x) : Layout a N B := by
  constructor
  · intro k; rw [he]; exact h.size k
  · intro k; rw [he]; exact h.length k
  · intro k x; rw [he]; exact h.values k x
  · simp [he,h.lengths_eq]
  · simp [he,h.labels_eq]
  · intro i hi
    have hi' : i < (M.array (a 1)).length := by simpa [he] using hi
    simpa [startAt,lengthAt,he] using h.span_bound i hi'

structure Data (r : Roles S) (c : CompareRoles S) (a : Arrays A) (M : Registers S A) (B : ℕ) : Prop where
  layout : Layout a M B
  outerBound : ∀ k, M.scalar (r k) ≤ B+1
  compareBound : ∀ k, M.scalar (c k) ≤ B+1
  compareScratch : M.scalar (c 7) = 0

omit [DecidableEq S] [DecidableEq A] in
private theorem startAt_getElem (a : Arrays A) (M : Registers S A) (i : ℕ)
    (h : i < (M.array (a 1)).length) :
    startAt a M i = (M.array (a 1))[i] := by simp [startAt,List.getElem?_eq_getElem h]

omit [DecidableEq S] [DecidableEq A] in
private theorem lengthAt_getElem (a : Arrays A) (M : Registers S A) (i : ℕ)
    (h : i < (M.array (a 2)).length) :
    lengthAt a M i = (M.array (a 2))[i] := by simp [lengthAt,List.getElem?_eq_getElem h]

omit [DecidableEq S] [DecidableEq A] in
private theorem labelAt_getElem (a : Arrays A) (M : Registers S A) (i : ℕ)
    (h : i < (M.array (a 3)).length) :
    labelAt a M i = (M.array (a 3))[i] := by simp [labelAt,List.getElem?_eq_getElem h]

omit [DecidableEq S] [DecidableEq A] in
private theorem nameAt_length (a : Arrays A) (M : Registers S A) (i B : ℕ)
    (h : Layout a M B) (hi : i < (M.array (a 1)).length) :
    (nameAt a M i).length = lengthAt a M i := by
  unfold nameAt span
  rw [List.length_take,List.length_drop,Nat.min_eq_left]
  have hb := h.span_bound i hi
  omega

omit [DecidableEq S] [DecidableEq A] in
theorem DisjointRoles.symm_at {r : Roles S} {c : CompareRoles S}
    (h : DisjointRoles r c) (i : Fin 11) (j : Fin 8) : c j ≠ r i := Ne.symm (h i j)

def compareNames (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) : RegCmd S A :=
  compareSpans c (a 0) (a 0) (r 7) (r 9) (r 8) (r 10)
    (h.symm_at 7) (h.symm_at 9) (h.symm_at 8) (h.symm_at 10)

theorem compareNames_preservesOuter (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) {M N : Registers S A} {t : ℕ}
    (he : RegExec (compareNames r c a h) M N t) (i : Fin 11) :
    N.scalar (r i) = M.scalar (r i) :=
  he.scalar_preserved _ (RegisterSlice.compareSpans_not_writesScalar c (a 0) (a 0)
    (r 7) (r 9) (r 8) (r 10) (r i) (h.symm_at 7) (h.symm_at 9) (h.symm_at 8)
    (h.symm_at 10) (h.symm_at i))

theorem compareNames_preservesArrays (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) {M N : Registers S A} {t : ℕ}
    (he : RegExec (compareNames r c a h) M N t) (b : A) :
    N.array b = M.array b :=
  he.array_preserved _ (RegisterSlice.compareSpans_not_writesArray c (a 0) (a 0)
    (r 7) (r 9) (r 8) (r 10) (h.symm_at 7) (h.symm_at 9) (h.symm_at 8) (h.symm_at 10) b)

/-- Exact span-name equality for two indexed occurrences with their
start and length fields already read into scalar registers. -/
theorem compareNames_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B i j : ℕ)
    (hd : Data r c a M B)
    (hi : i < (M.array (a 1)).length) (hj : j < (M.array (a 1)).length)
    (h₇ : M.scalar (r 7) = startAt a M j) (h₈ : M.scalar (r 8) = lengthAt a M j)
    (h₉ : M.scalar (r 9) = startAt a M i) (h₁₀ : M.scalar (r 10) = lengthAt a M i) :
    ∃ N t, t ≤ 400*(B+2)*(B+2) ∧ RegExec (compareNames r c a h) M N t ∧
      Data r c a N B ∧ (∀ k, N.scalar (r k) = M.scalar (r k)) ∧
      (∀ x, N.array x = M.array x) ∧
      N.scalar (c 5) = (if nameAt a M i = nameAt a M j then 1 else 0) := by
  have hs : SpanData c (a 0) (a 0) (r 7) (r 9) (r 8) (r 10) M B :=
    ⟨hd.layout.size 0,hd.layout.size 0,hd.layout.length 0,hd.layout.length 0,
      hd.layout.values 0,hd.layout.values 0,
      by rw [h₇,h₈]; exact hd.layout.span_bound j hj,
      by rw [h₉,h₁₀]; exact hd.layout.span_bound i hi,
      hd.compareBound,hd.compareScratch⟩
  obtain ⟨N,t,ht,he,hval,hcb,hcz⟩ := RegisterSlice.compareSpans_exec c (a 0) (a 0)
    (r 7) (r 9) (r 8) (r 10) (h.symm_at 7) (h.symm_at 9)
    (h.symm_at 8) (h.symm_at 10) M B hs
  have hscalar := compareNames_preservesOuter r c a h he
  have harr := compareNames_preservesArrays r c a h he
  have hout (k : Fin 11) : N.scalar (r k) ≤ B+1 := by rw [hscalar]; exact hd.outerBound _
  refine ⟨N,t,ht,he,⟨hd.layout.congr_arrays harr,hout,hcb,hcz⟩,hscalar,harr,?_⟩
  rw [h₇,h₈,h₉,h₁₀] at hval
  change N.scalar (c 5) = (if lengthAt a M j = lengthAt a M i ∧ nameAt a M j = nameAt a M i then 1 else 0) at hval
  by_cases heq : nameAt a M i = nameAt a M j
  · have hlen : lengthAt a M j = lengthAt a M i := by
      rw [← nameAt_length a M j B hd.layout hj,← nameAt_length a M i B hd.layout hi,heq]
    simpa [heq,hlen] using hval
  · simpa [heq,Ne.symm heq] using hval

omit [DecidableEq A] in
theorem Data.setOuter {r : Roles S} {c : CompareRoles S} {a : Arrays A}
    {M : Registers S A} {B : ℕ} (hd : Data r c a M B) (h : DisjointRoles r c)
    (k : Fin 11) (v : ℕ) (hv : v ≤ B+1) :
    Data r c a (M.setScalar (r k) v) B := by
  refine ⟨hd.layout.congr_arrays (fun _ => rfl),?_,?_,?_⟩
  · intro j
    by_cases he : j=k
    · subst j; simp [hv]
    · simpa [he] using hd.outerBound j
  · intro j
    rw [Registers.scalar_set_ne _ (h.symm_at k j)]
    exact hd.compareBound j
  · rw [Registers.scalar_set_ne _ (h.symm_at k 7)]
    exact hd.compareScratch

omit [DecidableEq S] [DecidableEq A] in
private theorem startAt_arrays {a : Arrays A} {M N : Registers S A}
    (he : ∀ x, N.array x = M.array x) (i : ℕ) : startAt a N i = startAt a M i := by simp [startAt,he]

omit [DecidableEq S] [DecidableEq A] in
private theorem lengthAt_arrays {a : Arrays A} {M N : Registers S A}
    (he : ∀ x, N.array x = M.array x) (i : ℕ) : lengthAt a N i = lengthAt a M i := by simp [lengthAt,he]

omit [DecidableEq S] [DecidableEq A] in
private theorem labelAt_arrays {a : Arrays A} {M N : Registers S A}
    (he : ∀ x, N.array x = M.array x) (i : ℕ) : labelAt a N i = labelAt a M i := by simp [labelAt,he]

omit [DecidableEq S] [DecidableEq A] in
private theorem nameAt_arrays {a : Arrays A} {M N : Registers S A}
    (he : ∀ x, N.array x = M.array x) (i : ℕ) : nameAt a N i = nameAt a M i := by simp [nameAt,span,startAt,lengthAt,he]

private theorem loadAt_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B : ℕ)
    (hd : Data r c a M B) (arr : Fin 4) (src dst : Fin 11) (hne : src ≠ dst)
    (hi : M.scalar (r src) < (M.array (a arr)).length) :
    ∃ t ≤ 30*(B+2),
      RegExec (.get (a arr) (r src) (r dst) (role_ne r hne)) M
        (M.setScalar (r dst) ((M.array (a arr))[M.scalar (r src)]'hi)) t ∧
      Data r c a (M.setScalar (r dst) ((M.array (a arr))[M.scalar (r src)]'hi)) B := by
  have hv := hd.layout.values arr _ (List.getElem_mem hi)
  have hs := hd.layout.size arr
  have hl := hd.layout.length arr
  have hdst := hd.outerBound dst
  exact ⟨(2*M.scalar (r dst)+1)+(9*(encodeCells (M.array (a arr))).length+10*M.scalar (r src)+10),by omega,getAt_exec M (a arr) (r src) (r dst) (role_ne r hne) hi,
    hd.setOuter h dst _ (by omega)⟩

def searchStep (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) : RegCmd S A :=
  .seq (.get (a 1) (r 3) (r 9) (role_ne r (by decide)))
    (.seq (.get (a 2) (r 3) (r 10) (role_ne r (by decide)))
      (.seq (compareNames r c a h)
        (.ifNonzero (c 5)
          (.seq (.get (a 3) (r 3) (r 6) (role_ne r (by decide)))
            (.seq (.inc (r 5)) (.clear (r 4))))
          (.seq (.inc (r 3)) (.dec (r 4))))))

def searchLoop (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) : RegCmd S A :=
  .whileNonzero (r 4) (searchStep r c a h)

/-- One actual preceding-occurrence test. All external scan controls
and arrays remain unchanged; on a match the label is read and the
search stops, otherwise the candidate index is advanced. -/
theorem searchStep_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B i j n : ℕ)
    (hd : Data r c a M B) (hi : i < j) (hj : j < (M.array (a 1)).length)
    (hj' : M.scalar (r 0) = j) (hi' : M.scalar (r 3) = i)
    (hn : M.scalar (r 4) = n+1) (hf : M.scalar (r 5) = 0)
    (h₇ : M.scalar (r 7) = startAt a M j) (h₈ : M.scalar (r 8) = lengthAt a M j) :
    ∃ N t, t ≤ 600*(B+2)*(B+2) ∧ RegExec (searchStep r c a h) M N t ∧
      Data r c a N B ∧ (∀ x, N.array x = M.array x) ∧
      N.scalar (r 0) = j ∧ N.scalar (r 1) = M.scalar (r 1) ∧
      N.scalar (r 2) = M.scalar (r 2) ∧
      N.scalar (r 7) = startAt a M j ∧ N.scalar (r 8) = lengthAt a M j ∧
      if nameAt a M i = nameAt a M j then
        N.scalar (r 5) = 1 ∧ N.scalar (r 4) = 0 ∧ N.scalar (r 6) = labelAt a M i
      else N.scalar (r 5) = 0 ∧ N.scalar (r 3) = i+1 ∧ N.scalar (r 4) = n := by
  have hia : i < (M.array (a 1)).length := hi.trans hj
  have hib : i < (M.array (a 2)).length := by rw [hd.layout.lengths_eq]; exact hia
  have hil : i < (M.array (a 3)).length := by rw [hd.layout.labels_eq]; exact hia
  have hia' : M.scalar (r 3) < (M.array (a 1)).length := by simpa [hi'] using hia
  obtain ⟨t₁,ht₁,h₁,hP⟩ := loadAt_exec r c a h M B hd 1 3 9 (by decide) hia'
  have hv₁ : (M.array (a 1))[M.scalar (r 3)] = startAt a M i := by
    rw [← startAt_getElem _ _ _ hia',hi']
  rw [hv₁] at h₁ hP
  let P := M.setScalar (r 9) (startAt a M i)
  have hpidx : P.scalar (r 3) = i := by simp [P,hi']
  have hib' : P.scalar (r 3) < (P.array (a 2)).length := by simpa [P,hpidx] using hib
  obtain ⟨t₂,ht₂,h₂,hQ⟩ := loadAt_exec r c a h P B hP 2 3 10 (by decide) hib'
  have hv₂ : (P.array (a 2))[P.scalar (r 3)] = lengthAt a M i := by
    rw [← lengthAt_getElem _ _ _ hib',hpidx]
    rfl
  rw [hv₂] at h₂ hQ
  let Q := P.setScalar (r 10) (lengthAt a M i)
  have haQ (x : A) : Q.array x = M.array x := rfl
  have hQ7 : Q.scalar (r 7) = startAt a Q j := by simp [Q,P,h₇,startAt]
  have hQ8 : Q.scalar (r 8) = lengthAt a Q j := by simp [Q,P,h₈,lengthAt]
  have hQ9 : Q.scalar (r 9) = startAt a Q i := by simp [Q,P,startAt]
  have hQ10 : Q.scalar (r 10) = lengthAt a Q i := by simp [Q,P,lengthAt]
  obtain ⟨R,t₃,ht₃,h₃,hR,hrscalar,hrarr,hrf⟩ := compareNames_exec r c a h Q B i j hQ
    (by simpa [Q,P] using hia) (by simpa [Q,P] using hj) hQ7 hQ8 hQ9 hQ10
  rw [nameAt_arrays haQ i,nameAt_arrays haQ j] at hrf
  have hra (x : A) : R.array x = M.array x := (hrarr x).trans (haQ x)
  have hridx : R.scalar (r 3) = i := by rw [hrscalar]; simp [Q,P,hi']
  have hrrem : R.scalar (r 4) = n+1 := by rw [hrscalar]; simp [Q,P,hn]
  have hrfound : R.scalar (r 5) = 0 := by rw [hrscalar]; simp [Q,P,hf]
  have hrj : R.scalar (r 0) = j := by rw [hrscalar]; simp [Q,P,hj']
  have hr7 : R.scalar (r 7) = startAt a M j := by rw [hrscalar]; simp [Q,P,h₇]
  have hr8 : R.scalar (r 8) = lengthAt a M j := by rw [hrscalar]; simp [Q,P,h₈]
  have hrl : R.scalar (r 1) = M.scalar (r 1) := by rw [hrscalar]; simp [Q,P]
  have hrn : R.scalar (r 2) = M.scalar (r 2) := by rw [hrscalar]; simp [Q,P]
  have hbase : t₁+t₂+t₃+1 ≤ 500*(B+2)*(B+2) := by
    have hsmall : t₁+t₂+1 ≤ 100*(B+2) := by omega
    have hsmall' : t₁+t₂+1 ≤ 100*(B+2)*(B+2) :=
      hsmall.trans (Nat.le_mul_of_pos_right _ (by omega))
    calc
      _ ≤ 100*(B+2)*(B+2)+400*(B+2)*(B+2) := by omega
      _ = _ := by ring
  by_cases heq : nameAt a M i = nameAt a M j
  · have hpos : 0 < R.scalar (c 5) := by simp [hrf,heq]
    have hRidx : R.scalar (r 3) < (R.array (a 3)).length := by rw [hridx,hra]; exact hil
    obtain ⟨t₄,ht₄,h₄,hT⟩ := loadAt_exec r c a h R B hR 3 3 6 (by decide) hRidx
    have hv₄ : (R.array (a 3))[R.scalar (r 3)] = labelAt a M i := by
      rw [← labelAt_getElem _ _ _ hRidx,hridx,labelAt_arrays hra i]
    rw [hv₄] at h₄ hT
    let T := R.setScalar (r 6) (labelAt a M i)
    let V := T.setScalar (r 5) (T.scalar (r 5)+1)
    let N := V.setScalar (r 4) 0
    have hTv : T.scalar (r 5) = 0 := by simp [T,hrfound]
    have hV : Data r c a V B := hT.setOuter h 5 _ (by rw [hTv]; omega)
    have hN : Data r c a N B := hV.setOuter h 4 0 (by omega)
    have h₅ := RegExec.inc T (r 5)
    have h₆ := RegExec.clear V (r 4)
    have hVrem : V.scalar (r 4) = n+1 := by simp [V,T,hrrem]
    rw [hVrem] at h₆
    have hh := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃
      (RegExec.ifTrue (q := .seq (.inc (r 3)) (.dec (r 4))) hpos
        (RegExec.seq h₄ (RegExec.seq h₅ h₆)))))
    refine ⟨N,_,?_,hh,hN,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
    · have hremB := hd.outerBound 4
      rw [hn] at hremB
      have hsmall : t₄+1+(2*(n+1)+1) ≤ 100*(B+2) := by omega
      have hsmall' := hsmall.trans (Nat.le_mul_of_pos_right (100*(B+2)) (by omega : 0 < B+2))
      rw [show 600*(B+2)*(B+2) = 500*(B+2)*(B+2)+100*(B+2)*(B+2) by ring]
      omega
    · intro x; simp [N,V,T,hra]
    · simp [N,V,T,hrj]
    · simp [N,V,T,hrl]
    · simp [N,V,T,hrn]
    · simp [N,V,T,hr7]
    · simp [N,V,T,hr8]
    · simp [heq,N,V,T,hrfound]
  · have hzero : R.scalar (c 5) = 0 := by simp [hrf,heq]
    let T := R.setScalar (r 3) (R.scalar (r 3)+1)
    let N := T.setScalar (r 4) (T.scalar (r 4)-1)
    have hT : Data r c a T B := hR.setOuter h 3 _
      (by rw [hridx]; have hl := hd.layout.length 1; omega)
    have hN : Data r c a N B := hT.setOuter h 4 _
      ((Nat.sub_le _ _).trans (hT.outerBound 4))
    have hh : RegExec (searchStep r c a h) M N (t₁+(t₂+(t₃+(1+(1+1))))) := by
      unfold searchStep
      exact RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃
        (RegExec.ifFalse hzero (RegExec.seq (RegExec.inc R (r 3)) (RegExec.dec T (r 4))))))
    refine ⟨N,_,?_,hh,hN,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
    · have hsmall : 2 ≤ 100*(B+2)*(B+2) := (by omega : 2 ≤ 100*(B+2)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
      rw [show 600*(B+2)*(B+2) = 500*(B+2)*(B+2)+100*(B+2)*(B+2) by ring]
      omega
    · intro x; simp [N,T,hra]
    · simp [N,T,hrj]
    · simp [N,T,hrl]
    · simp [N,T,hrn]
    · simp [N,T,hr7]
    · simp [N,T,hr8]
    · simp [heq,N,T,hrfound,hridx,hrrem]

/-- Search every preceding occurrence in the interval, until an
equal binary name is found. -/
def EarlierMatch (a : Arrays A) (M : Registers S A) (j i n : ℕ) : Prop :=
  ∃ p, i ≤ p ∧ p < i+n ∧ nameAt a M p = nameAt a M j

theorem searchLoop_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B i j n : ℕ)
    (hd : Data r c a M B) (hij : i+n ≤ j) (hj : j < (M.array (a 1)).length)
    (hj' : M.scalar (r 0) = j) (hi' : M.scalar (r 3) = i)
    (hn : M.scalar (r 4) = n) (hf : M.scalar (r 5) = 0)
    (h₇ : M.scalar (r 7) = startAt a M j) (h₈ : M.scalar (r 8) = lengthAt a M j) :
    ∃ N t, t ≤ 601*(B+2)*(B+2)*(n+1) ∧ RegExec (searchLoop r c a h) M N t ∧
      Data r c a N B ∧ (∀ x, N.array x = M.array x) ∧
      N.scalar (r 0) = j ∧ N.scalar (r 1) = M.scalar (r 1) ∧
      N.scalar (r 2) = M.scalar (r 2) ∧ N.scalar (r 4) = 0 ∧
      ((N.scalar (r 5) = 0 ∧ ¬EarlierMatch a M j i n) ∨
        (N.scalar (r 5) = 1 ∧ ∃ p, i ≤ p ∧ p < i+n ∧ nameAt a M p = nameAt a M j ∧
          N.scalar (r 6) = labelAt a M p)) := by
  induction n generalizing M i with
  | zero =>
    refine ⟨M,1,?_,RegExec.whileFalse hn,hd,fun _ => rfl,hj',rfl,rfl,hn,?_⟩
    · simp
      exact (by omega : 1 ≤ 601*(B+2)).trans (Nat.le_mul_of_pos_right _ (by omega))
    · exact Or.inl ⟨hf,by rintro ⟨p,hp,hp',_⟩; omega⟩
  | succ n ih =>
    have hi : i < j := by omega
    obtain ⟨N,t,ht,h₁,hN,haN,hjN,h1N,h2N,h7N,h8N,hresult⟩ :=
      searchStep_exec r c a h M B i j n hd hi hj hj' hi' hn hf h₇ h₈
    have hpos : 0 < M.scalar (r 4) := by omega
    by_cases heq : nameAt a M i = nameAt a M j
    · rw [ite_eq_left heq] at hresult
      obtain ⟨hfound,hrem,hlabel⟩ := hresult
      refine ⟨N,1+t+1,?_,RegExec.whileTrue hpos h₁ (RegExec.whileFalse hrem),
        hN,haN,hjN,h1N,h2N,hrem,Or.inr ⟨hfound,i,le_rfl,by omega,heq,hlabel⟩⟩
      have hb : 1+t+1 ≤ 601*(B+2)*(B+2) := by
        have hsmall : 2 ≤ (B+2)*(B+2) := (by omega : 2 ≤ B+2).trans
          (Nat.le_mul_of_pos_right _ (by omega))
        rw [show 601*(B+2)*(B+2)=600*(B+2)*(B+2)+(B+2)*(B+2) by ring]
        omega
      exact hb.trans (Nat.le_mul_of_pos_right _ (by omega))
    · rw [ite_eq_right heq] at hresult
      obtain ⟨hfound,hidx,hrem⟩ := hresult
      obtain ⟨P,u,hu,h₂,hP,haP,hjP,h1P,h2P,hremP,hres⟩ :=
        ih N (i+1) hN (by omega) (by rw [haN]; exact hj) hjN hidx hrem hfound
          (by rw [startAt_arrays haN]; exact h7N)
          (by rw [lengthAt_arrays haN]; exact h8N)
      refine ⟨P,1+t+u,?_,RegExec.whileTrue hpos h₁ h₂,hP,
        fun x => (haP x).trans (haN x),hjP,h1P.trans h1N,h2P.trans h2N,hremP,?_⟩
      · have hb : 1+t ≤ 601*(B+2)*(B+2) := by
          have hsmall : 1 ≤ (B+2)*(B+2) := by
            have hp : 0 < (B+2)*(B+2) := by positivity
            omega
          rw [show 601*(B+2)*(B+2)=600*(B+2)*(B+2)+(B+2)*(B+2) by ring]
          omega
        rw [Nat.mul_succ]; omega
      · rcases hres with ⟨hfound,hnone⟩|⟨hfound,p,hp,hp',heq',hlabel⟩
        · refine Or.inl ⟨hfound,?_⟩
          rintro ⟨p,hp,hp',heq'⟩
          by_cases hpEq : p=i
          · subst p; exact heq heq'
          · exact hnone ⟨p,by omega,by omega,by rw [nameAt_arrays haN p,nameAt_arrays haN j]; exact heq'⟩
        · rw [nameAt_arrays haN p,nameAt_arrays haN j] at heq'
          rw [labelAt_arrays haN p] at hlabel
          exact Or.inr ⟨hfound,p,by omega,by omega,heq',hlabel⟩

/-- The processed occurrence prefix has received exactly the dense
labels 0,...,d-1, with equality precisely name equality. -/
structure DensePrefix (a : Arrays A) (M : Registers S A) (j d : ℕ) : Prop where
  distinct_le : d ≤ j
  label_bound : ∀ v ∈ M.array (a 3), v ≤ (M.array (a 1)).length
  range : ∀ i < j, labelAt a M i < d
  relation : ∀ i < j, ∀ k < j, labelAt a M i = labelAt a M k ↔ nameAt a M i = nameAt a M k
  occupied : ∀ v < d, ∃ i < j, labelAt a M i = v

/-- A single label-array write, all names retained. -/
structure LabelChange (a : Arrays A) (M N : Registers S A) (j v : ℕ) : Prop where
  raw : N.array (a 0) = M.array (a 0)
  start : N.array (a 1) = M.array (a 1)
  length : N.array (a 2) = M.array (a 2)
  labels : N.array (a 3) = (M.array (a 3)).set j v

omit [DecidableEq S] [DecidableEq A] in
theorem LabelChange.name_eq {a : Arrays A} {M N : Registers S A} {j v : ℕ}
    (h : LabelChange a M N j v) (i : ℕ) : nameAt a N i = nameAt a M i := by
  simp [nameAt,span,startAt,lengthAt,h.raw,h.start,h.length]

omit [DecidableEq S] [DecidableEq A] in
theorem LabelChange.label_new {a : Arrays A} {M N : Registers S A} {j v : ℕ}
    (h : LabelChange a M N j v) (hj : j < (M.array (a 3)).length) :
    labelAt a N j = v := by
  simp [labelAt,h.labels,hj]

omit [DecidableEq S] [DecidableEq A] in
theorem LabelChange.label_old {a : Arrays A} {M N : Registers S A} {j v : ℕ}
    (h : LabelChange a M N j v) (i : ℕ) (hi : i ≠ j) :
    labelAt a N i = labelAt a M i := by
  simp [labelAt,h.labels,Ne.symm hi]

private theorem all_le_set (xs : List ℕ) (B j v : ℕ) (hv : v ≤ B)
    (h : ∀ x ∈ xs, x ≤ B) :
    ∀ x ∈ xs.set j v, x ≤ B := by
  induction xs generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero =>
      intro x hx
      simp at hx
      rcases hx with rfl|hx
      · exact hv
      · exact h x (List.mem_cons_of_mem _ hx)
    | succ j =>
      intro x hx
      simp only [List.set_cons_succ,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact h _ List.mem_cons_self
      · exact ih j (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx

omit [DecidableEq S] [DecidableEq A] in
theorem DensePrefix.extend {a : Arrays A} {M N : Registers S A} {j d v d' : ℕ}
    (hp : DensePrefix a M j d) (hj : j < (M.array (a 1)).length)
    (hj' : j < (M.array (a 3)).length)
    (hc : LabelChange a M N j v)
    (hcase : (∃ p < j, nameAt a M p = nameAt a M j ∧ v = labelAt a M p ∧ d'=d) ∨
      ((∀ p < j, nameAt a M p ≠ nameAt a M j) ∧ v=d ∧ d'=d+1)) :
    DensePrefix a N (j+1) d' := by
  have hdj := hp.distinct_le
  have hv : v ≤ (M.array (a 1)).length := by
    rcases hcase with ⟨p,hp',_,rfl,_⟩|⟨_,rfl,_⟩
    · have hb := hp.range p hp'; omega
    · omega
  have hbnd : ∀ x ∈ N.array (a 3), x ≤ (N.array (a 1)).length := by
    rw [hc.labels,hc.start]
    exact all_le_set _ _ j v hv hp.label_bound
  have hnew := hc.label_new hj'
  have hold (i : ℕ) (hi : i<j) : labelAt a N i = labelAt a M i :=
    hc.label_old i (by omega)
  have hname (i : ℕ) := hc.name_eq i
  rcases hcase with ⟨p,hp',heq,hv',rfl⟩|⟨hneq,hvEq,hdEq⟩
  · refine ⟨by omega,hbnd,?_ ,?_ ,?_⟩
    · intro i hi
      by_cases hi' : i=j
      · subst i; rw [hnew,hv']; exact hp.range p hp'
      · rw [hold i (by omega)]; exact hp.range i (by omega)
    · intro i hi k hk
      by_cases hi' : i=j <;> by_cases hk' : k=j
      · subst i; subst k; simp
      · subst i
        rw [hnew,hv',hold k (by omega),hname,hname]
        rw [← heq]
        exact hp.relation p hp' k (by omega)
      · subst k
        rw [hnew,hv',hold i (by omega),hname,hname,← heq]
        exact hp.relation i (by omega) p hp'
      · rw [hold i (by omega),hold k (by omega),hname,hname]
        exact hp.relation i (by omega) k (by omega)
    · intro v hv
      obtain ⟨i,hi,he⟩ := hp.occupied v hv
      exact ⟨i,by omega,(hold i hi).trans he⟩
  · rw [hdEq]
    have hnew' : labelAt a N j = d := hnew.trans hvEq
    refine ⟨by omega,hbnd,?_ ,?_ ,?_⟩
    · intro i hi
      by_cases hi' : i=j
      · subst i; rw [hnew']; omega
      · rw [hold i (by omega)]
        have hb := hp.range i (by omega)
        omega
    · intro i hi k hk
      by_cases hi' : i=j <;> by_cases hk' : k=j
      · subst i; subst k; simp
      · subst i
        rw [hnew',hold k (by omega),hname,hname]
        have hl := hp.range k (by omega)
        have hn := hneq k (by omega)
        exact ⟨fun h => False.elim (by omega),fun h => False.elim (hn h.symm)⟩
      · subst k
        rw [hnew',hold i (by omega),hname,hname]
        have hl := hp.range i (by omega)
        have hn := hneq i (by omega)
        exact ⟨fun h => False.elim (by omega),fun h => False.elim (hn h)⟩
      · rw [hold i (by omega),hold k (by omega),hname,hname]
        exact hp.relation i (by omega) k (by omega)
    · intro v hv
      by_cases he : v=d
      · exact ⟨j,by omega,hnew'.trans he.symm⟩
      · obtain ⟨i,hi,he'⟩ := hp.occupied v (by omega)
        exact ⟨i,by omega,(hold i hi).trans he'⟩

/-- Read the current occurrence's immutable span and reset the
preceding-occurrence search controls. -/
def prepareSearch (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (.get (a 1) (r 0) (r 7) (role_ne r (by decide)))
    (.seq (.get (a 2) (r 0) (r 8) (role_ne r (by decide)))
      (.seq (.clear (r 3)) (.seq (.copy (r 0) (r 4) (role_ne r (by decide))) (.clear (r 5)))))

theorem prepareSearch_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B j : ℕ)
    (hd : Data r c a M B) (hj : j < (M.array (a 1)).length) (hj' : M.scalar (r 0) = j) :
    ∃ N t, t ≤ 100*(B+2) ∧ RegExec (prepareSearch r a) M N t ∧ Data r c a N B ∧
      (∀ x, N.array x = M.array x) ∧ N.scalar (r 0) = j ∧
      N.scalar (r 1) = M.scalar (r 1) ∧ N.scalar (r 2) = M.scalar (r 2) ∧
      N.scalar (r 3) = 0 ∧ N.scalar (r 4) = j ∧ N.scalar (r 5) = 0 ∧
      N.scalar (r 7) = startAt a M j ∧ N.scalar (r 8) = lengthAt a M j := by
  have hi : M.scalar (r 0) < (M.array (a 1)).length := by rw [hj']; exact hj
  obtain ⟨n,hn,h₁,hP⟩ := loadAt_exec r c a h M B hd 1 0 7 (by decide) hi
  have hv₁ : (M.array (a 1))[M.scalar (r 0)] = startAt a M j := by
    rw [← startAt_getElem _ _ _ hi,hj']
  rw [hv₁] at h₁ hP
  let P := M.setScalar (r 7) (startAt a M j)
  have hPindex : P.scalar (r 0) = j := by simp [P,hj']
  have hip : P.scalar (r 0) < (P.array (a 2)).length := by
    rw [hPindex]
    simpa [P,hd.layout.lengths_eq] using hj
  obtain ⟨m,hm,h₂,hQ⟩ := loadAt_exec r c a h P B hP 2 0 8 (by decide) hip
  have hv₂ : (P.array (a 2))[P.scalar (r 0)] = lengthAt a M j := by
    rw [← lengthAt_getElem _ _ _ hip,hPindex]
    rfl
  rw [hv₂] at h₂ hQ
  let Q := P.setScalar (r 8) (lengthAt a M j)
  let U := Q.setScalar (r 3) 0
  let V := U.setScalar (r 4) (U.scalar (r 0))
  let N := V.setScalar (r 5) 0
  have hU : Data r c a U B := hQ.setOuter h 3 0 (by omega)
  have hV : Data r c a V B := hU.setOuter h 4 _ (hU.outerBound 0)
  have hN : Data r c a N B := hV.setOuter h 5 0 (by omega)
  have hh := RegExec.seq h₁ (RegExec.seq h₂
    (RegExec.seq (RegExec.clear Q (r 3)) (RegExec.seq
      (RegExec.copy U (r 0) (r 4) (role_ne r (by decide))) (RegExec.clear V (r 5)))))
  refine ⟨N,_,?_,hh,hN,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · have h3 := hd.outerBound 3
    have h4 := hd.outerBound 4
    have h5 := hd.outerBound 5
    have hL := hd.layout.length 1
    simp [V,U,Q,P,hj']
    omega
  · intro x; rfl
  · simp [N,V,U,Q,P,hj']
  · simp [N,V,U,Q,P]
  · simp [N,V,U,Q,P]
  · simp [N,V,U,Q,P]
  · simp [N,V,U,Q,P,hj']
  · simp [N]
  · simp [N,V,U,Q,P]
  · simp [N,V,U,Q,P]

omit [DecidableEq S] in
/-- The label-array budget is uniform for every possible dense
labeling of these occurrences. -/
theorem Data.setLabel {r : Roles S} {c : CompareRoles S} {a : Arrays A}
    {M : Registers S A} {B j v : ℕ} (hd : Data r c a M B)
    (hb : ∀ v ∈ M.array (a 3), v ≤ (M.array (a 1)).length)
    (hv : v ≤ (M.array (a 1)).length)
    (hs : ((M.array (a 1)).length+1)*(M.array (a 1)).length ≤ B) :
    Data r c a (M.setArray (a 3) ((M.array (a 3)).set j v)) B := by
  let N := M.setArray (a 3) ((M.array (a 3)).set j v)
  have he (k : Fin 4) (hk : k ≠ 3) : N.array (a k) = M.array (a k) :=
    Registers.array_set_ne _ (arr_ne a hk) _
  have he3 : N.array (a 3) = (M.array (a 3)).set j v := by simp [N]
  have hbound := all_le_set (M.array (a 3)) (M.array (a 1)).length j v hv hb
  have hlen3 : (N.array (a 3)).length = (M.array (a 1)).length := by
    simp [he3,hd.layout.labels_eq]
  have hdata : Layout a N B := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro k
      by_cases hk : k=3
      · subst k
        refine (encodeCells_length_le_of_all_le (N.array (a 3)) (M.array (a 1)).length ?_).trans ?_
        · rw [he3]; exact hbound
        · rw [hlen3]; exact hs
      · rw [he k hk]
        exact hd.layout.size k
    · intro k
      by_cases hk : k=3
      · subst k; rw [hlen3]; exact hd.layout.length 1
      · rw [he k hk]; exact hd.layout.length k
    · intro k x hx
      by_cases hk : k=3
      · subst k; rw [he3] at hx
        exact (hbound x hx).trans (hd.layout.length 1)
      · rw [he k hk] at hx; exact hd.layout.values k x hx
    · rw [he _ (by decide),he _ (by decide),hd.layout.lengths_eq]
    · rw [hlen3,he _ (by decide)]
    · intro i hi
      have h₀ := he 0 (by decide)
      have h₁ := he 1 (by decide)
      have h₂ := he 2 (by decide)
      rw [h₁] at hi
      simpa [startAt,lengthAt,h₀,h₁,h₂] using hd.layout.span_bound i hi
  exact ⟨hdata,hd.outerBound,hd.compareBound,hd.compareScratch⟩

omit [DecidableEq S] [DecidableEq A] in
theorem DensePrefix.congr_arrays {a : Arrays A} {M N : Registers S A} {j d : ℕ}
    (hp : DensePrefix a M j d) (he : ∀ x, N.array x = M.array x) : DensePrefix a N j d := by
  refine ⟨hp.distinct_le,?_,?_,?_,?_⟩
  · rw [he,he]; exact hp.label_bound
  · intro i hi; rw [labelAt_arrays he]; exact hp.range i hi
  · intro i hi k hk
    rw [labelAt_arrays he i,labelAt_arrays he k,nameAt_arrays he i,nameAt_arrays he k]
    exact hp.relation i hi k hk
  · intro v hv
    obtain ⟨i,hi,he'⟩ := hp.occupied v hv
    exact ⟨i,hi,(labelAt_arrays he i).trans he'⟩

def commitLabel (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (.ifNonzero (r 5) .skip
      (.seq (.copy (r 2) (r 6) (role_ne r (by decide))) (.inc (r 2))))
    (.seq (.put (a 3) (r 0) (r 6) (role_ne r (by decide)))
      (.seq (.inc (r 0)) (.dec (r 1))))

/-- Actual label write after the earlier-occurrence search. Allocate
a fresh label precisely when the name had no earlier occurrence. -/
theorem commitLabel_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B j d n : ℕ)
    (hd : Data r c a M B) (hp : DensePrefix a M j d)
    (hbudget : ((M.array (a 1)).length+1)*(M.array (a 1)).length ≤ B)
    (hj : j < (M.array (a 1)).length) (hj' : M.scalar (r 0) = j)
    (hn : M.scalar (r 1) = n+1) (hd' : M.scalar (r 2) = d)
    (hres : (M.scalar (r 5) = 0 ∧ ∀ p < j, nameAt a M p ≠ nameAt a M j) ∨
      (M.scalar (r 5) = 1 ∧ ∃ p < j, nameAt a M p = nameAt a M j ∧
        M.scalar (r 6) = labelAt a M p)) :
    ∃ N t d', t ≤ 100*(B+2) ∧ RegExec (commitLabel r a) M N t ∧
      Data r c a N B ∧ DensePrefix a N (j+1) d' ∧
      N.array (a 0) = M.array (a 0) ∧ N.array (a 1) = M.array (a 1) ∧
      N.array (a 2) = M.array (a 2) ∧
      N.scalar (r 0) = j+1 ∧ N.scalar (r 1) = n ∧ N.scalar (r 2) = d' := by
  have hdj := hp.distinct_le
  have hL := hd.layout.length 1
  have hbranch : ∃ P t v d', t ≤ 10*(B+2) ∧
      RegExec (.ifNonzero (r 5) .skip
        (.seq (.copy (r 2) (r 6) (role_ne r (by decide))) (.inc (r 2)))) M P t ∧
      Data r c a P B ∧ (∀ x, P.array x = M.array x) ∧
      P.scalar (r 0) = j ∧ P.scalar (r 1) = n+1 ∧ P.scalar (r 2) = d' ∧
      P.scalar (r 6) = v ∧
      ((∃ p < j, nameAt a M p = nameAt a M j ∧ v=labelAt a M p ∧ d'=d) ∨
        ((∀ p < j, nameAt a M p ≠ nameAt a M j) ∧ v=d ∧ d'=d+1)) := by
    rcases hres with ⟨hzero,hnone⟩|⟨hone,p,hp',heq,hlabel⟩
    · let P₁ := M.setScalar (r 6) d
      let P := P₁.setScalar (r 2) (d+1)
      have h₁ := RegExec.copy M (r 2) (r 6) (role_ne r (by decide))
      rw [hd'] at h₁
      have hP1 : Data r c a P₁ B := hd.setOuter h 6 d (by omega)
      have hP : Data r c a P B := hP1.setOuter h 2 (d+1) (by omega)
      have hp2 : P₁.scalar (r 2) = d := by simp [P₁,hd']
      have h₂ : RegExec (.inc (r 2)) P₁ P 1 := by simpa [P,hp2] using RegExec.inc P₁ (r 2)
      have h₆ := hd.outerBound 6
      refine ⟨P,_,d,d+1,by omega,RegExec.ifFalse hzero (RegExec.seq h₁ h₂),
        hP,fun _ => rfl,?_ ,?_ ,?_ ,?_ ,Or.inr ⟨hnone,rfl,rfl⟩⟩
      · simp [P,P₁,hj']
      · simp [P,P₁,hn]
      · simp [P]
      · simp [P,P₁]
    · refine ⟨M,2,M.scalar (r 6),d,by omega,
        RegExec.ifTrue (by omega) (RegExec.skip M),hd,fun _ => rfl,hj',hn,hd',rfl,
        Or.inl ⟨p,hp',heq,hlabel,rfl⟩⟩
  obtain ⟨P,t₁,v,d',ht₁,h₁,hP,haP,hjP,hnP,hdP,hvP,hcase⟩ := hbranch
  have hv : v ≤ (M.array (a 1)).length := by
    rcases hcase with ⟨p,hp',_,rfl,_⟩|⟨_,rfl,_⟩
    · have hb := hp.range p hp'; omega
    · omega
  have hjlabel : j < (M.array (a 3)).length := by rw [hd.layout.labels_eq]; exact hj
  have hiP : P.scalar (r 0) < (P.array (a 3)).length := by rw [hjP,haP]; exact hjlabel
  let Q := P.setArray (a 3) ((P.array (a 3)).set j v)
  have h₂ : RegExec (.put (a 3) (r 0) (r 6) (role_ne r (by decide))) P Q
      (6*(encodeCells (P.array (a 3))).length+10*j+6*v+10) := by
    apply RegCmd.evalStraight_correct
    simp [RegCmd.evalStraight,hjP,hvP,Q,haP,hjlabel]
  have hQ : Data r c a Q B := hP.setLabel (j := j) (v := v)
    (by rw [haP,haP]; exact hp.label_bound) (by rw [haP]; exact hv)
    (by rw [haP]; exact hbudget)
  let U := Q.setScalar (r 0) (j+1)
  let N := U.setScalar (r 1) n
  have hU : Data r c a U B := hQ.setOuter h 0 _ (by omega)
  have hN : Data r c a N B := hU.setOuter h 1 _ (by have hl := hd.outerBound 1; rw [hn] at hl; omega)
  have h₃ : RegExec (.inc (r 0)) Q U 1 := by simpa [Q,U,hjP] using RegExec.inc Q (r 0)
  have h₄ : RegExec (.dec (r 1)) U N 1 := by simpa [U,Q,N,hnP] using RegExec.dec U (r 1)
  have hc : LabelChange a M N j v := by
    constructor
    · simp [N,U,Q,Registers.array_set_ne _ (arr_ne a (by decide : (0:Fin 4) ≠ 3)),haP]
    · simp [N,U,Q,Registers.array_set_ne _ (arr_ne a (by decide : (1:Fin 4) ≠ 3)),haP]
    · simp [N,U,Q,Registers.array_set_ne _ (arr_ne a (by decide : (2:Fin 4) ≠ 3)),haP]
    · simp [N,U,Q,haP]
  have hpN := hp.extend hj hjlabel hc hcase
  have hsize := hP.layout.size 3
  refine ⟨N,_,d',by omega,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄)),
    hN,hpN,hc.raw,hc.start,hc.length,by simp [N,U,Q],by simp [N],by simp [N,U,Q,hdP]⟩

def denseStep (r : Roles S) (c : CompareRoles S) (a : Arrays A) (h : DisjointRoles r c) : RegCmd S A :=
  .seq (prepareSearch r a) (.seq (searchLoop r c a h) (commitLabel r a))

def denseLoop (r : Roles S) (c : CompareRoles S) (a : Arrays A) (h : DisjointRoles r c) : RegCmd S A :=
  .whileNonzero (r 1) (denseStep r c a h)

/-- A complete occurrence step of the actual dense-naming algorithm,
with polynomial symbol-step complexity. -/
theorem denseStep_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B j d n : ℕ)
    (hd : Data r c a M B) (hp : DensePrefix a M j d)
    (hbudget : ((M.array (a 1)).length+1)*(M.array (a 1)).length ≤ B)
    (hj : j < (M.array (a 1)).length) (hj' : M.scalar (r 0) = j)
    (hn : M.scalar (r 1) = n+1) (hd' : M.scalar (r 2) = d) :
    ∃ N t d', t ≤ 900*(B+2)*(B+2)*(B+2) ∧ RegExec (denseStep r c a h) M N t ∧
      Data r c a N B ∧ DensePrefix a N (j+1) d' ∧
      N.array (a 0) = M.array (a 0) ∧ N.array (a 1) = M.array (a 1) ∧
      N.array (a 2) = M.array (a 2) ∧
      N.scalar (r 0) = j+1 ∧ N.scalar (r 1) = n ∧ N.scalar (r 2) = d' := by
  obtain ⟨P,t,ht,h₁,hP,haP,hjP,h1P,h2P,hiP,hnP,hfP,h7P,h8P⟩ :=
    prepareSearch_exec r c a h M B j hd hj hj'
  obtain ⟨Q,u,hu,h₂,hQ,haQ,hjQ,h1Q,h2Q,hrQ,hres⟩ := searchLoop_exec r c a h P B 0 j j
    hP (by omega) (by rw [haP]; exact hj) hjP hiP hnP hfP
    (by rw [startAt_arrays haP]; exact h7P) (by rw [lengthAt_arrays haP]; exact h8P)
  have ha (x : A) : Q.array x = M.array x := (haQ x).trans (haP x)
  have hres' : (Q.scalar (r 5) = 0 ∧ ∀ p < j, nameAt a Q p ≠ nameAt a Q j) ∨
      (Q.scalar (r 5) = 1 ∧ ∃ p < j, nameAt a Q p = nameAt a Q j ∧
        Q.scalar (r 6) = labelAt a Q p) := by
    rcases hres with ⟨hf,hnone⟩|⟨hf,p,_,hp',heq,hlab⟩
    · refine Or.inl ⟨hf,?_⟩
      intro p hp' heq
      apply hnone
      exact ⟨p,by omega,by omega,by simpa [nameAt_arrays haQ] using heq⟩
    · refine Or.inr ⟨hf,p,by omega,?_ ,?_⟩
      · simpa [nameAt_arrays haQ] using heq
      · simpa [labelAt_arrays haQ] using hlab
  obtain ⟨N,v,d',hv,h₃,hN,hpN,hra,hsa,hla,hjN,hrN,hdN⟩ :=
    commitLabel_exec r c a h Q B j d n hQ (hp.congr_arrays ha)
      (by rw [ha]; exact hbudget) (by rw [ha]; exact hj) hjQ (h1Q.trans (h1P.trans hn))
      (h2Q.trans (h2P.trans hd')) hres'
  refine ⟨N,_,d',?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hN,hpN,
    hra.trans (ha _),hsa.trans (ha _),hla.trans (ha _),hjN,hrN,hdN⟩
  have hL := hd.layout.length 1
  have hu' : u ≤ 601*(B+2)*(B+2)*(B+2) := hu.trans
    (Nat.mul_le_mul_left _ (by omega))
  have htv : t+v ≤ 299*(B+2)*(B+2)*(B+2) :=
    (by omega : t+v ≤ 299*(B+2)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < B+2)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < B+2)))
  rw [show 900*(B+2)*(B+2)*(B+2) =
    299*(B+2)*(B+2)*(B+2)+601*(B+2)*(B+2)*(B+2) by ring]
  omega

/-- The complete dense-label execution, visiting each occurrence
once and checking at most the already processed prefix. -/
theorem denseLoop_exec (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (M : Registers S A) (B j d n : ℕ)
    (hd : Data r c a M B) (hp : DensePrefix a M j d)
    (hbudget : ((M.array (a 1)).length+1)*(M.array (a 1)).length ≤ B)
    (hj : j+n = (M.array (a 1)).length) (hj' : M.scalar (r 0) = j)
    (hn : M.scalar (r 1) = n) (hd' : M.scalar (r 2) = d) :
    ∃ N t d', t ≤ 901*(B+2)*(B+2)*(B+2)*(n+1) ∧
      RegExec (denseLoop r c a h) M N t ∧ Data r c a N B ∧
      DensePrefix a N (j+n) d' ∧
      N.array (a 0) = M.array (a 0) ∧ N.array (a 1) = M.array (a 1) ∧
      N.array (a 2) = M.array (a 2) ∧ N.scalar (r 2) = d' ∧ N.scalar (r 1) = 0 := by
  induction n generalizing M j d with
  | zero =>
    refine ⟨M,1,d,?_,RegExec.whileFalse hn,hd,by simpa using hp,rfl,rfl,rfl,hd',hn⟩
    simp
    have hp : 1 ≤ 901*(B+2) := by omega
    exact hp.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < B+2)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < B+2)))
  | succ n ih =>
    have hjlt : j < (M.array (a 1)).length := by omega
    obtain ⟨P,t,d',ht,h₁,hP,hpP,hra,hsa,hla,hjP,hnP,hdP⟩ :=
      denseStep_exec r c a h M B j d n hd hp hbudget hjlt hj' hn hd'
    obtain ⟨N,u,d'',hu,h₂,hN,hpN,hraN,hsaN,hlaN,hdN,hrem⟩ :=
      ih P (j+1) d' hP hpP (by rw [hsa]; exact hbudget)
        (by rw [hsa]; omega) hjP hnP hdP
    refine ⟨N,1+t+u,d'',?_,RegExec.whileTrue (by omega) h₁ h₂,hN,
      by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hpN,
      hraN.trans hra,hsaN.trans hsa,hlaN.trans hla,hdN,hrem⟩
    have ht' : 1+t ≤ 901*(B+2)*(B+2)*(B+2) := by
      have hp : 0 < (B+2)*(B+2)*(B+2) := by positivity
      rw [show 901*(B+2)*(B+2)*(B+2) =
        900*(B+2)*(B+2)*(B+2)+(B+2)*(B+2)*(B+2) by ring]
      omega
    rw [Nat.mul_succ]; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense
