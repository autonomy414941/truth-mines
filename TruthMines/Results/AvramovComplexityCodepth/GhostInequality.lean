module

public import TruthMines.Results.AvramovComplexityCodepth.KernelLengths
public import TruthMines.Results.AvramovComplexityCodepth.TopTerm
public import TruthMines.Results.AvramovComplexityCodepth.KoszulGrade

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev CutState (R : Type u) [CommRing R] := FiniteComplex R × List ℕ

def cutStep (X : FiniteMod R) (D : CutState R) : CutState R :=
  match D with
  | (A,[]) => (A,[])
  | (A,n::ns) => (advance X A n,ns)

abbrev stateComplex (X : FiniteMod R) (D : CutState R) : FiniteComplex R :=
  tailProduct X D.1 D.2

def stepMap (X : FiniteMod R) (D : CutState R) :
    (stateComplex X D).obj ⟶ (stateComplex X (cutStep X D)).obj :=
  match D with
  | (A,[]) => 0
  | (A,n::ns) => cutConnector X A n ns

def stateAfter (X : FiniteMod R) (D : CutState R) : ℕ → CutState R
  | 0 => D
  | j+1 => stateAfter X (cutStep X D) j

theorem stateAfter_succ (X : FiniteMod R) (D : CutState R) (j : ℕ) :
    stateAfter X D (j+1)=cutStep X (stateAfter X D j) := by
  induction j generalizing D with
  | zero => rfl
  | succ j ih =>
    exact ih (cutStep X D)

abbrev stateAt (X : FiniteMod R) (D : CutState R) (j : ℕ) : FiniteComplex R :=
  stateComplex X (stateAfter X D j)

def stateMap (X : FiniteMod R) (D : CutState R) (j : ℕ) :
    (stateAt X D j).obj ⟶ (stateAt X D (j+1)).obj :=
  stepMap X (stateAfter X D j) ≫
    eqToHom (congrArg (fun D' : CutState R => (stateComplex X D').obj)
      (stateAfter_succ X D j).symm)

theorem stateAfter_free (X : FiniteMod R) (D : CutState R)
    (h : ∀ i, Module.Free R (D.1.obj.X i)) (j : ℕ) :
    ∀ i, Module.Free R ((stateAfter X D j).1.obj.X i) := by
  induction j generalizing D with
  | zero => exact h
  | succ j ih =>
    apply ih
    rcases D with ⟨A,ns⟩
    cases ns with
    | nil => exact h
    | cons n ns => exact advance_free X A h n

theorem stateAfter_minimal (X : FiniteMod R) (D : CutState R)
    (h : MinimalComplex D.1.obj) (j : ℕ) :
    MinimalComplex (stateAfter X D j).1.obj := by
  induction j generalizing D with
  | zero => exact h
  | succ j ih =>
    apply ih
    rcases D with ⟨A,ns⟩
    cases ns with
    | nil => exact h
    | cons n ns => exact advance_minimal X A h n

theorem stepMap_maximal (X : FiniteMod R) (D : CutState R) (h : MinimalComplex D.1.obj) (i : ℤ) :
    MaximalImage ((stepMap X D).f i) := by
  rcases D with ⟨A,ns⟩
  cases ns with
  | nil => exact maximalImage_zero _ _
  | cons n ns => exact cutConnector_maximal X A h n ns i

/-- The defect estimate uses the minimum of the source and middle
lengths. This minimum is crucial: even at a variable cut the profile
is controlled by the original Betti envelope. -/
def cutLoss (F : LengthTheory R) (X : FiniteMod R) (i : ℤ) (D : CutState R) : ℝ :=
  match D with
  | (A,[]) => 0
  | (A,n::ns) => min (F.value i (tailProduct X A (n::ns)))
      (F.value i (middleProduct X A ns))

def errorTotal (F : LengthTheory R) (X : FiniteMod R) (i : ℤ) (A : FiniteComplex R) :
    List ℕ → ℝ
  | [] => 0
  | n::ns => cutLoss F X i (A,n::ns) + errorTotal F X i (advance X A n) ns

theorem sum_cutLoss (F : LengthTheory R) (X : FiniteMod R) (i : ℤ) (D : CutState R) :
    ∑ j∈range D.2.length, cutLoss F X i (stateAfter X D j) = errorTotal F X i D.1 D.2 := by
  rcases D with ⟨A,ns⟩
  induction ns generalizing A with
  | nil => simp [errorTotal]
  | cons n ns ih =>
    simp only [List.length_cons, sum_range_succ', stateAfter, cutStep, ih, errorTotal]
    ring

theorem kernelLength_comp_iso {M N P : ModuleCat.{u} R} (f : M ⟶ N)
    (g : N ⟶ P) [IsIso g] : kernelLength (f≫g)=kernelLength f := by
  have he : LinearMap.ker (f≫g).hom=LinearMap.ker f.hom := by
    ext x
    change g.hom (f.hom x)=0 ↔ f.hom x=0
    constructor
    · intro h
      exact ((ModuleCat.mono_iff_injective g).mp inferInstance) (h.trans (map_zero g.hom).symm)
    · intro h
      rw [h,map_zero]
  unfold kernelLength
  rw [he]

theorem stateMap_kernel_bound (G : MaximalGenerators R) (X : FiniteMod R)
    (D : CutState R) (j : ℕ) (hj : j<D.2.length) (i : ℤ) :
    kernelLength (homologyMap (map (𝟙 G.complex.obj) (stateMap X D j)) (-i)) ≤
      cutLoss G.baseTheory X i (stateAfter X D j) := by
  have hlen : (stateAfter X D j).2.length=D.2.length-j := by
    induction j generalizing D with
    | zero => simp [stateAfter]
    | succ j ih =>
      rcases D with ⟨A,ns⟩
      cases ns with
      | nil => simp at hj
      | cons n ns =>
        change (stateAfter X (advance X A n,ns) j).2.length=_
        rw [ih _ (by simpa using hj)]
        simp <;> omega
  let E := stateAfter X D j
  have hE : E.2 ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
  let F := leftFunctor G.complex.obj ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i)
  change kernelLength (F.map (stateMap X D j)) ≤ _
  unfold stateMap
  rw [Functor.map_comp, kernelLength_comp_iso]
  change kernelLength (F.map (stepMap X E)) ≤ cutLoss G.baseTheory X i E
  rcases E with ⟨A,ns⟩
  cases ns with
  | nil => exact (hE rfl).elim
  | cons n ns => exact cutConnector_kernel_bound G X A n ns i

/-- Length of the initial homology is at most the sum of kernel losses
when the composite of the actual chain-induced maps is zero. -/
theorem ghost_length_bound (G : MaximalGenerators R) (X : FiniteMod R)
    (D : CutState R) (r : ℕ) (hr : r=D.2.length) (i : ℤ)
    (hz : homologyIter G.complex.obj (fun j => (stateAt X D j).obj)
      (stateMap X D) (-i) r = 0) :
    G.length (stateComplex X D) i ≤ errorTotal G.baseTheory X i D.1 D.2 := by
  let K := G.complex.obj
  let L := fun j => (stateAt X D j).obj
  let f := stateMap X D
  let g := fun j => ModuleCat.ofHom (homologyIter K L f (-i) j)
  have hsum : ∀ j≤r, kernelLength (g j) ≤
      ∑ k∈range j, cutLoss G.baseTheory X i (stateAfter X D k) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [g,homologyIter,kernelLength,Module.length_eq_zero]
    | succ j ih =>
      intro hj
      have he : g (j+1)=g j ≫ homologyMap (map (𝟙 K) (f j)) (-i) := rfl
      rw [he,sum_range_succ]
      exact (kernelLength_comp _ _
        (G.tensor_homology_length_ne_top (stateAt X D 0) (-i))
        (G.tensor_homology_length_ne_top (stateAt X D j) (-i))).trans
        (add_le_add (ih (by omega)) (stateMap_kernel_bound G X D j (by omega) i))
  have hg : g r=0 := by dsimp only [g]; rw [hz]; rfl
  have h := hsum r le_rfl
  rw [hg, kernelLength_zero, hr, sum_cutLoss] at h
  exact h

/-- For every vector of c+1 cuts, the complete ghost composition is zero.
This yields an inequality between the product of actual Betti ranks and
all its successive genuine homology-loss terms. -/
theorem cut_product_inequality (G : MaximalGenerators R) (X : FiniteMod R) (c : ℕ)
    (hc : c≤G.e)
    (hh : ∀ j : ℤ, j < -(c:ℤ) → IsZero (G.complex.obj.homology j))
    (ns : List ℕ) (hn : ns.length=c+1) :
    (ns.map (bettiSeq X)).prod ≤
      errorTotal G.baseTheory X (ns.sum:ℤ) (unitCpx R) ns := by
  let D : CutState R := (unitCpx R,ns)
  have hz := homologyIter_zero G.complex.obj (fun j => (stateAt X D j).obj) (stateMap X D)
    (-(ns.sum:ℤ)) G.e c hc G.complex.zero
    (fun j hj => G.complex_zero_lower j (by omega)) hh
    (fun j => by
      rw [← G.generates, Ideal.span_le]
      rintro _ ⟨k,rfl⟩
      let v := Pi.basisFun R (Fin G.e) k
      have h := (G.complexHomotopy v).homologyMap_eq j
      rw [homologyMap_scalar, homologyMap_zero, G.covector_basis k] at h
      apply Module.mem_annihilator.mpr
      intro z
      have he := congrArg (fun f : G.complex.obj.homology j ⟶ _ => f.hom z) h
      simpa [ModuleCat.hom_smul] using he)
    (fun j k => by
      letI := tailProduct_free X (stateAfter X D j).1 (stateAfter_free X D unit_free j)
        (stateAfter X D j).2 k
      infer_instance)
    (fun j hj k => by
      simp only [stateMap, HomologicalComplex.comp_f]
      exact maximalImage_comp (stepMap_maximal X _ (stateAfter_minimal X D unit_minimal j) k) _)
  exact (initial_length_lower G X ns).trans (ghost_length_bound G X D (c+1) hn.symm _ hz)

end TruthMines.Results.AvramovComplexityCodepth
