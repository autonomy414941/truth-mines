module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInitStep

/-! Complete initialization of the canonical clause-family bitset
from the actual native formula. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit

open FiniteStackTM2.Structured CookLevin Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

noncomputable def prefixFamily {φ : CNF} {d : ℕ} (L : Labeling φ d) (n : ℕ) : ClauseFamily (Fin (2*d)) :=
  (univ.filter fun j : Fin φ.length => j.val<n).image L.indexedClause

@[simp] theorem prefixFamily_zero {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    prefixFamily L 0=∅ := by simp [prefixFamily]

theorem prefixFamily_succ {φ : CNF} {d : ℕ} (L : Labeling φ d) (n : ℕ) (hn : n<φ.length) :
    prefixFamily L (n+1)=insert (L.indexedClause ⟨n,hn⟩) (prefixFamily L n) := by
  unfold prefixFamily
  have he : (univ.filter fun j : Fin φ.length => j.val<n+1) =
      insert ⟨n,hn⟩ (univ.filter fun j : Fin φ.length => j.val<n) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [he,image_insert]

theorem prefixFamily_full {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    prefixFamily L φ.length=L.indexedFamily := by
  unfold prefixFamily Labeling.indexedFamily Labeling.family
  rw [image_image]
  congr 1
  ext j
  simp

def initLoop (r : Roles S) (a : Arrays A) : RegCmd S A := forRange (r 0) (r 20) (step r a)

theorem initLoop_exec (r : Roles S) (a : Arrays A) (k B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) (hw : ∀ c∈φ, c.length≤k)
    (hB : (clauseBase (2*d))^k≤B) (hmB : 2*d+2≤B) (hφB : φ.length≤B)
    (M : Registers S A) (h : Data r a M B φ d L)
    (hF : FamilyBits k (∅ : ClauseFamily (Fin (2*d))) (M.array (a 3)))
    (hi : M.scalar (r 0)=0) (hr : M.scalar (r 20)=φ.length) :
    ∃ N t, t ≤ (codeCost B d+100*(B+3)+3)*φ.length+1 ∧ RegExec (initLoop r a) M N t ∧
      Data r a N B φ d L ∧ FamilyBits k L.indexedFamily (N.array (a 3)) := by
  let P := fun (i : ℕ) (N : Registers S A) =>
    Data r a N B φ d L ∧ FamilyBits k (prefixFamily L i) (N.array (a 3))
  have hbody : ∀ i<φ.length, ∀ V : Registers S A, V.scalar (r 0)=i → V.scalar (r 20)=φ.length-i →
      P i V → ∃ N t, t ≤ codeCost B d+100*(B+3) ∧ RegExec (step r a) V N t ∧
        P (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 20) (φ.length-(i+1))) := by
    intro i hi V hi' hr' hP
    let j : Fin φ.length := ⟨i,hi⟩
    obtain ⟨N,t,ht,hN,hD,hF⟩ := step_exec r a k B φ d L j (hw _ (List.getElem_mem hi))
      hB hmB V hP.1 hi' (prefixFamily L i) hP.2
    let U := (N.setScalar (r 0) (i+1)).setScalar (r 20) (φ.length-(i+1))
    have he (x : Fin 22) (h0 : x≠0) (h20 : x≠20) : U.scalar (r x)=N.scalar (r x) :=
      (Registers.scalar_set_ne _ (ne r h20) _).trans (Registers.scalar_set_ne _ (ne r h0) _)
    refine ⟨N,t,ht,hN,?_,?_⟩
    · change Data r a U B φ d L
      refine ⟨hD.layout.congr (fun _ => rfl),hD.records.congr (fun _ => rfl),
        ?_,(he 19 (by decide) (by decide)).trans hD.literalCount,
        (he 18 (by decide) (by decide)).trans hD.count⟩
      intro x
      by_cases h0 : x=0
      · subst x
        rw [show U.scalar (r 0)=i+1 by simp [U,Registers.scalar_set_ne _ (ne r (by decide : (0:Fin 22)≠20))]]
        omega
      by_cases h20 : x=20
      · subst x; simp [U]; omega
      rw [he x h0 h20]
      exact hD.bound x
    · change FamilyBits k (prefixFamily L (i+1)) (N.array (a 3))
      rw [prefixFamily_succ L i hi]
      exact hF
  have h0 : ¬(step r a : RegCmd S A).writesScalar (r 0) :=
    step_writesScalar r a _ (fun j hj hj' => ne r (fun e => by have hv := congrArg Fin.val e; omega)) (ne r (by decide))
  have h20 : ¬(step r a : RegCmd S A).writesScalar (r 20) :=
    step_writesScalar r a _ (fun j hj hj' => ne r (fun e => by have hv := congrArg Fin.val e; omega)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 0) (r 20) (ne r (by decide))
    (step r a) φ.length _ P h0 h20 hbody M 0 (by omega) hi (by simpa) ⟨h,by simpa using hF⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,by simpa [prefixFamily_full] using hP.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit
