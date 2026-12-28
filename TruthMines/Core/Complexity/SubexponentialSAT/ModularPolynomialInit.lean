module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedFill

/-! Actual initialization of a truncated constant polynomial. The
coefficient vector begins with the given residue followed by zeros. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem constantCoeffs (J : ℕ) (hJ : 0 < J) (z : ZMod p) :
    Coeffs J (Polynomial.C z) (z.val::List.replicate (J-1) 0) := by
  constructor
  · simp; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ZMod.val_lt _
    · have := List.eq_of_mem_replicate hx
      subst x
      exact (Fact.out : p.Prime).pos
  · intro i hi _
    cases i with
    | zero => simp [Polynomial.coeff_C]
    | succ i =>
      have hlt : i < J-1 := by omega
      simp [hlt]

theorem linearCoeffs (J : ℕ) (hJ : 2≤J) (z : ZMod p) :
    Coeffs J (Polynomial.C z+Polynomial.X) (z.val::1::List.replicate (J-2) 0) := by
  constructor
  · simp; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ZMod.val_lt _
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (Fact.out : p.Prime).one_lt
    · have := List.eq_of_mem_replicate hx
      subst x
      exact (Fact.out : p.Prime).pos
  · intro i hi _
    cases i with
    | zero => simp [Polynomial.coeff_C]
    | succ i =>
      cases i with
      | zero =>
        have hp : 1 < p := (Fact.out : p.Prime).one_lt
        simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
      | succ i =>
        have hlt : i < J-2 := by omega
        simp [Polynomial.coeff_X,hlt]

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def initConst (a : A) (rem zero one src : S) : BoundedLanguage.Cmd S A :=
  .seq (BoundedLanguage.allocate a rem zero one) (.cons a src)

theorem initConst_exec (a : A) (rem zero one src : S)
    (hrz : rem≠zero) (hro : rem≠one) (hrs : rem≠src) (M : Registers S A) (B J : ℕ)
    (hJ : 0 < J) (hJB : J≤B) (z : ZMod p) (hM : Bounded B M)
    (hr : M.scalar rem=J-1) (hz : M.scalar zero=0) (ho : M.scalar one=1) (hs : M.scalar src=z.val) :
    ∃ N,BoundedLanguage.Exec B (initConst a rem zero one src) M N (3*(J-1)+3) ∧ Bounded B N ∧
      Coeffs J (Polynomial.C z) (N.array a) := by
  obtain ⟨P,hP,hPb,hPa,_⟩ := BoundedLanguage.allocate_exec a rem zero one hrz hro B (J-1) 0 M hr hz ho hM
  have hframe : ¬(BoundedLanguage.allocate a rem zero one).writesScalar src := by
    simp [BoundedLanguage.allocate,BoundedLanguage.Cmd.writesScalar,BoundedLanguage.fillArray_writesScalar _ _ _ _ _ hrs]
  have hPs : P.scalar src=z.val := (hP.scalar_preserved _ hframe).trans hs
  let N := P.setArray a (z.val::List.replicate (J-1) 0)
  have h₂ : BoundedLanguage.Exec B (.cons a src) P N 1 := by
    simpa [N,hPa,hPs] using BoundedLanguage.Exec.cons P a src hPb
  have hN : Bounded B N := hPb.setArray a _ (by simp; omega) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hPs ▸ hPb.scalar src
    · have := List.eq_of_mem_replicate hx; omega)
  refine ⟨N,?_,hN,by simpa [N] using constantCoeffs J hJ z⟩
  simpa [initConst,Nat.add_assoc] using BoundedLanguage.Exec.seq hP h₂

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
