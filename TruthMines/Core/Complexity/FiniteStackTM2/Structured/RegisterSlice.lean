module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArrayOps

/-! Exact comparison of two array spans, including binary identifiers
whose numerical values need never be materialized. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Left pointer, right pointer, remaining length, the two read cells,
overall equality marker, cell equality marker and arithmetic scratch. -/
abbrev Roles (S : Type) := Fin 8 ↪ S

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 8} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 8}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] set_role_ne

def step (r : Roles S) (a b : A) : RegCmd S A :=
  .seq (.get a (r 0) (r 3) (role_ne r (by decide)))
    (.seq (.get b (r 1) (r 4) (role_ne r (by decide)))
      (.seq (markEQ (r 3) (r 4) (r 6) (r 7) (role_ne r (by decide)) (role_ne r (by decide)))
        (.seq (.ifNonzero (r 6) .skip (.clear (r 5)))
          (.seq (.inc (r 0)) (.seq (.inc (r 1)) (.dec (r 2)))))))

def compare (r : Roles S) (a b : A) : RegCmd S A :=
  .whileNonzero (r 2) (step r a b)

def span (xs : List ℕ) (i n : ℕ) : List ℕ := (xs.drop i).take n

private theorem span_succ (xs : List ℕ) (i n : ℕ) (hi : i < xs.length) :
    span xs i (n+1) = xs[i] :: span xs (i+1) n := by
  unfold span
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- A data bound for the two compared arrays and the scratch cells.
It is independent of any numerical interpretation of their contents
as whole binary words. -/
structure DataBound (r : Roles S) (a b : A) (M : Registers S A) (B : ℕ) : Prop where
  left_size : (encodeCells (M.array a)).length ≤ B
  right_size : (encodeCells (M.array b)).length ≤ B
  left_length : (M.array a).length ≤ B
  right_length : (M.array b).length ≤ B
  left_values : ∀ x ∈ M.array a, x ≤ B
  right_values : ∀ x ∈ M.array b, x ≤ B
  scratch_left : M.scalar (r 3) ≤ B
  scratch_right : M.scalar (r 4) ≤ B
  cell_flag : M.scalar (r 6) ≤ 1
  overall_flag : M.scalar (r 5) ≤ 1
  scratch_zero : M.scalar (r 7) = 0

private theorem step_exec (r : Roles S) (a b : A) (M : Registers S A) (B : ℕ)
    (hh : DataBound r a b M B)
    (hi : M.scalar (r 0) < (M.array a).length)
    (hj : M.scalar (r 1) < (M.array b).length)
    (_hn : 0 < M.scalar (r 2)) :
    ∃ N t, t ≤ 200*(B+2) ∧ RegExec (step r a b) M N t ∧
      (∀ c : A, N.array c = M.array c) ∧ DataBound r a b N B ∧
      N.scalar (r 0) = M.scalar (r 0)+1 ∧
      N.scalar (r 1) = M.scalar (r 1)+1 ∧
      N.scalar (r 2) = M.scalar (r 2)-1 ∧
      N.scalar (r 5) = (if (M.array a)[M.scalar (r 0)] = (M.array b)[M.scalar (r 1)]
        then M.scalar (r 5) else 0) := by
  let x := (M.array a)[M.scalar (r 0)]
  let y := (M.array b)[M.scalar (r 1)]
  have hx : x ≤ B := hh.left_values x (List.getElem_mem hi)
  have hy : y ≤ B := hh.right_values y (List.getElem_mem hj)
  let P := M.setScalar (r 3) x
  have h₁ := getAt_exec M a (r 0) (r 3) (role_ne r (by decide)) hi
  have hPj : P.scalar (r 1) = M.scalar (r 1) := by simp [P]
  have hj' : P.scalar (r 1) < (P.array b).length := by simpa [P] using hj
  have h₂ := getAt_exec P b (r 1) (r 4) (role_ne r (by decide)) hj'
  have hPval : (P.array b)[P.scalar (r 1)] = y := by simp [P,y]
  rw [hPval,hPj] at h₂
  let Q := P.setScalar (r 4) y
  have hQx : Q.scalar (r 3) = x := by simp [Q,P]
  have hQy : Q.scalar (r 4) = y := by simp [Q]
  have hQt : Q.scalar (r 7) = 0 := by simp [Q,P,hh.scratch_zero]
  obtain ⟨u,hu,h₃⟩ := markEQ_exec Q (r 3) (r 4) (r 6) (r 7)
    (role_ne r (by decide)) (role_ne r (by decide)) (role_ne r (by decide))
    (role_ne r (by decide)) (role_ne r (by decide)) hQt
  rw [hQx,hQy] at h₃ hu
  let U := Q.setScalar (r 6) (if x = y then 1 else 0)
  let V := U.setScalar (r 5) (if x = y then M.scalar (r 5) else 0)
  have hUeq : U.scalar (r 6) = (if x=y then 1 else 0) := by simp [U]
  have hUflag : U.scalar (r 5) = M.scalar (r 5) := by simp [U,Q,P]
  have h₄ : ∃ v ≤ 4, RegExec (.ifNonzero (r 6) .skip (.clear (r 5))) U V v := by
    by_cases he : x=y
    · have hpos : 0 < U.scalar (r 6) := by simp [hUeq,he]
      have hV : V = U := by dsimp [V]; rw [ite_eq_left he,← hUflag,Registers.setScalar_self]
      rw [hV]
      exact ⟨2,by decide,RegExec.ifTrue hpos (RegExec.skip U)⟩
    · have hzero : U.scalar (r 6) = 0 := by simp [hUeq,he]
      have hh' := RegExec.clear U (r 5)
      rw [hUflag] at hh'
      have hbound := hh.overall_flag
      exact ⟨1+(2*M.scalar (r 5)+1),by omega,by simpa [V,he] using RegExec.ifFalse (p := (.skip : RegCmd S A)) hzero hh'⟩
  obtain ⟨v,hv,h₄⟩ := h₄
  let W := V.setScalar (r 0) (V.scalar (r 0)+1)
  let Z := W.setScalar (r 1) (W.scalar (r 1)+1)
  let N := Z.setScalar (r 2) (Z.scalar (r 2)-1)
  have he := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄
    (RegExec.seq (RegExec.inc V (r 0)) (RegExec.seq (RegExec.inc W (r 1)) (RegExec.dec Z (r 2)))))))
  have ha (c : A) : N.array c = M.array c := by simp [N,Z,W,V,U,Q,P]
  have hiN : N.scalar (r 0) = M.scalar (r 0)+1 := by simp [N,Z,W,V,U,Q,P]
  have hjN : N.scalar (r 1) = M.scalar (r 1)+1 := by simp [N,Z,W,V,U,Q,P]
  have hnN : N.scalar (r 2) = M.scalar (r 2)-1 := by simp [N,Z,W,V,U,Q,P]
  have hxN : N.scalar (r 3) = x := by simp [N,Z,W,V,U,Q,P]
  have hyN : N.scalar (r 4) = y := by simp [N,Z,W,V,U,Q,P]
  have heN : N.scalar (r 6) = (if x=y then 1 else 0) := by simp [N,Z,W,V,U,Q,P]
  have hfN : N.scalar (r 5) = (if x=y then M.scalar (r 5) else 0) := by simp [N,Z,W,V,U,Q,P]
  have htN : N.scalar (r 7) = 0 := by simp [N,Z,W,V,U,Q,P,hh.scratch_zero]
  have hdata : DataBound r a b N B := by
    refine ⟨?_,?_,?_,?_,?_,?_,by omega,by omega,?_,?_,htN⟩
    · rw [ha]; exact hh.left_size
    · rw [ha]; exact hh.right_size
    · rw [ha]; exact hh.left_length
    · rw [ha]; exact hh.right_length
    · rw [ha]; exact hh.left_values
    · rw [ha]; exact hh.right_values
    · rw [heN]; split <;> omega
    · rw [hfN]; split <;> [exact hh.overall_flag; omega]
  refine ⟨N,_,?_,he,ha,hdata,hiN,hjN,hnN,hfN⟩
  have hQe : Q.scalar (r 6) ≤ 1 := by simpa [Q,P] using hh.cell_flag
  have hlenA := hh.left_size
  have hlenB := hh.right_size
  have hLA := hh.left_length
  have hLB := hh.right_length
  have hx0 := hh.scratch_left
  have hy0 := hh.scratch_right
  simp [P]
  omega

/-- Actual span comparison with polynomial symbol-step cost, even
when the spans are variable-length binary identifiers. The array
data are never changed by the comparison. -/
theorem compare_exec (r : Roles S) (a b : A) (M : Registers S A) (B : ℕ)
    (hh : DataBound r a b M B)
    (hi : M.scalar (r 0)+M.scalar (r 2) ≤ (M.array a).length)
    (hj : M.scalar (r 1)+M.scalar (r 2) ≤ (M.array b).length) :
    ∃ N t, t ≤ 201*(B+2)*(M.scalar (r 2)+1) ∧ RegExec (compare r a b) M N t ∧
      (∀ c : A, N.array c = M.array c) ∧ DataBound r a b N B ∧
      N.scalar (r 0) = M.scalar (r 0)+M.scalar (r 2) ∧
      N.scalar (r 1) = M.scalar (r 1)+M.scalar (r 2) ∧
      N.scalar (r 2) = 0 ∧
      N.scalar (r 5) = (if span (M.array a) (M.scalar (r 0)) (M.scalar (r 2)) =
        span (M.array b) (M.scalar (r 1)) (M.scalar (r 2)) then M.scalar (r 5) else 0) := by
  generalize hn : M.scalar (r 2) = n at hi hj ⊢
  induction n generalizing M with
  | zero =>
    refine ⟨M,1,by simp; omega,RegExec.whileFalse hn,fun _ => rfl,hh,by simp,by simp,hn,?_⟩
    simp [span]
  | succ n ih =>
    have hia : M.scalar (r 0) < (M.array a).length := by omega
    have hjb : M.scalar (r 1) < (M.array b).length := by omega
    obtain ⟨N,t,ht,h₁,ha,hN,hiN,hjN,hnN,hfN⟩ :=
      step_exec r a b M B hh hia hjb (by omega)
    have hn' : N.scalar (r 2) = n := by omega
    obtain ⟨P,m,hm,h₂,haP,hP,hiP,hjP,hnP,hfP⟩ := ih N hN hn'
      (by rw [hiN,ha]; omega) (by rw [hjN,ha]; omega)
    rw [hiN] at hiP
    rw [hjN] at hjP
    rw [ha a,ha b,hiN,hjN,hfN] at hfP
    refine ⟨P,1+t+m,?_,RegExec.whileTrue (by omega) h₁ h₂,
      fun c => (haP c).trans (ha c),hP,by omega,by omega,hnP,?_⟩
    · have htb : 1+t ≤ 201*(B+2) := by omega
      rw [Nat.mul_succ]; omega
    · rw [span_succ _ _ _ hia,span_succ _ _ _ hjb]
      simp only [List.cons.injEq]
      by_cases he : (M.array a)[M.scalar (r 0)] = (M.array b)[M.scalar (r 1)] <;>
        by_cases ht' : span (M.array a) (M.scalar (r 0)+1) n =
          span (M.array b) (M.scalar (r 1)+1) n <;> simpa [he,ht'] using hfP

end TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice
