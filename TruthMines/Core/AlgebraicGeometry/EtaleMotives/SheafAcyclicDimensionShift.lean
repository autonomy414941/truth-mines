module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Dimension shifting for sheaf cohomology

The actual short exact sequences of consecutive cycles in an acyclic
resolution induce natural iterated connecting homomorphisms. The first
connecting morphism from degree zero is surjective and its kernel is
exactly the preceding image.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex AddCommGrpCat

universe u v w

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

variable (R : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ)

/-- The consecutive-cycle short complex of a resolution. -/
abbrev resolutionCycleShort (n : ℕ) : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
  ShortComplex.mk (R.iCycles n) (R.toCycles n (n+1)) (by
    rw [← cancel_mono (R.iCycles (n+1)), Category.assoc, toCycles_i, iCycles_d, zero_comp])

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] in
theorem resolutionCycleShortExact (hR : ∀ n, R.ExactAt (n+1)) (n : ℕ) :
    (resolutionCycleShort R n).ShortExact := by
  let T := R.sc' n (n+1) (n+2)
  have ex : T.Exact := (R.exactAt_iff' (i := n) (j := n+1) (k := n+2) (by simp) (by simp [CochainComplex.next])).1 (hR n)
  have h : Epi (R.toCycles n (n+1)) := by
    let e := R.cyclesIsoSc' n (n+1) (n+2) (by simp) (by simp [CochainComplex.next])
    let : Epi T.toCycles := ex.epi_toCycles
    have he : T.toCycles ≫ e.inv = R.toCycles n (n+1) := by
      rw [← cancel_mono (R.iCycles (n+1)), Category.assoc]
      change T.toCycles ≫ e.inv ≫ R.iCycles (n+1) = _
      rw [cyclesIsoSc'_inv_iCycles, ShortComplex.toCycles_i, toCycles_i]
      rfl
    rw [← he]
    infer_instance
  let : Mono (resolutionCycleShort R n).f := inferInstanceAs (Mono (R.iCycles n))
  refine { mono_f := inferInstance, epi_g := h, exact := ?_ }
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro A a ha
  have ha' : a ≫ R.d n (n+1) = 0 := by
    change a ≫ R.toCycles n (n+1) = 0 at ha
    rw [← toCycles_i, ← Category.assoc, ha, zero_comp]
  exact ⟨R.liftCycles a (n+1) (by simp [CochainComplex.next]) ha', R.liftCycles_i a (n+1) (by simp [CochainComplex.next]) ha'⟩

variable (hR : ∀ n, R.ExactAt (n+1))
  (hac : ∀ n q : ℕ, Subsingleton (Sheaf.H (R.X n) (q+1)))

/-- A positive-degree connecting homomorphism is an isomorphism when
the middle object is acyclic. -/
def resolutionCycleShiftOne (n q : ℕ) :
    Sheaf.H (R.cycles (n+1)) (q+1) ≃+ Sheaf.H (R.cycles n) (q+2) := by
  let h := resolutionCycleShortExact R hR n
  let d := Sheaf.H.δ h (q+1) (q+2) rfl
  apply AddEquiv.ofBijective d
  constructor
  · intro a b hab
    have hz : d (a-b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₃ h (a-b) rfl hz
    have hmid : Subsingleton (Sheaf.H (resolutionCycleShort R n).X₂ (q+1)) := hac n q
    have hy0 : y = 0 := hmid.elim _ _
    rw [hy0, map_zero] at hy
    exact (sub_eq_zero.mp hy.symm)
  · intro a
    have hmid : Subsingleton (Sheaf.H (resolutionCycleShort R n).X₂ (q+2)) := hac n (q+1)
    exact Sheaf.H.longSequence_exact₁ h a (hmid.elim _ _) rfl

/-- Degree reached by iterating connecting morphisms. -/
def shiftDegree : ℕ → ℕ → ℕ
  | 0, q => q+1
  | n+1, q => shiftDegree n (q+1)

theorem shiftDegree_eq (n q : ℕ) : shiftDegree n q = n+q+1 := by
  induction n generalizing q with
  | zero => simp [shiftDegree]
  | succ n ih => simp only [shiftDegree, ih]; omega

/-- Iterated dimension shifting, using the actual connecting homomorphisms. -/
def resolutionShiftToZero (n q : ℕ) :
    Sheaf.H (R.cycles n) (q+1) ≃+ Sheaf.H (R.cycles 0) (shiftDegree n q) := by
  induction n generalizing q with
  | zero => exact AddEquiv.refl _
  | succ n ih =>
    change Sheaf.H (R.cycles (n+1)) (q+1) ≃+
      Sheaf.H (R.cycles 0) (shiftDegree n (q+1))
    exact (resolutionCycleShiftOne R hR hac n q).trans (ih (q+1))

theorem resolutionShiftToZero_succ (n q : ℕ) (x : Sheaf.H (R.cycles (n+1)) (q+1)) :
    resolutionShiftToZero R hR hac (n+1) q x =
      resolutionShiftToZero R hR hac n (q+1) (resolutionCycleShiftOne R hR hac n q x) := rfl

variable {R' : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ}

/-- A cochain morphism induces a morphism of consecutive-cycle sequences. -/
def resolutionCycleShortMap (f : R ⟶ R') (n : ℕ) :
    resolutionCycleShort R n ⟶ resolutionCycleShort R' n where
  τ₁ := cyclesMap f n
  τ₂ := f.f n
  τ₃ := cyclesMap f (n+1)
  comm₁₂ := by exact cyclesMap_i f n
  comm₂₃ := by
    symm
    change R.toCycles n (n+1) ≫ cyclesMap f (n+1) = f.f n ≫ R'.toCycles n (n+1)
    rw [← cancel_mono (R'.iCycles (n+1)), Category.assoc, Category.assoc, cyclesMap_i,
      ← Category.assoc, toCycles_i, toCycles_i, Hom.comm]

variable (hR' : ∀ n, R'.ExactAt (n+1))
  (hac' : ∀ n q : ℕ, Subsingleton (Sheaf.H (R'.X n) (q+1)))

theorem resolutionCycleShiftOne_natural (f : R ⟶ R') (n q : ℕ)
    (x : Sheaf.H (R.cycles (n+1)) (q+1)) :
    resolutionCycleShiftOne R' hR' hac' n q (Sheaf.H.map (cyclesMap f (n+1)) (q+1) x) =
      Sheaf.H.map (cyclesMap f n) (q+2) (resolutionCycleShiftOne R hR hac n q x) :=
  Sheaf.H.δ_naturality (q+1) (q+2) rfl
    (resolutionCycleShortExact R hR n) (resolutionCycleShortExact R' hR' n)
    (resolutionCycleShortMap R f n) x

theorem resolutionShiftToZero_natural (f : R ⟶ R') (n q : ℕ)
    (x : Sheaf.H (R.cycles n) (q+1)) :
    resolutionShiftToZero R' hR' hac' n q (Sheaf.H.map (cyclesMap f n) (q+1) x) =
      Sheaf.H.map (cyclesMap f 0) (shiftDegree n q) (resolutionShiftToZero R hR hac n q x) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [resolutionShiftToZero_succ, resolutionShiftToZero_succ,
      resolutionCycleShiftOne_natural]
    exact ih (q+1) _

/-- The boundary map in positive resolution degree, followed by dimension shifting. -/
def resolutionBoundary (n : ℕ) :
    Sheaf.H (R.cycles (n+1)) 0 →+ Sheaf.H (R.cycles 0) (shiftDegree n 0) :=
  (resolutionShiftToZero R hR hac n 0).toAddMonoidHom.comp
    (Sheaf.H.δ (resolutionCycleShortExact R hR n) 0 1 rfl)

theorem resolutionBoundary_surjective (n : ℕ) :
    Function.Surjective (resolutionBoundary R hR hac n) := by
  intro y
  let y' := (resolutionShiftToZero R hR hac n 0).symm y
  have hmid : Subsingleton (Sheaf.H (resolutionCycleShort R n).X₂ 1) := hac n 0
  obtain ⟨x, hx⟩ := Sheaf.H.longSequence_exact₁
    (resolutionCycleShortExact R hR n) y' (hmid.elim _ _) rfl
  exact ⟨x, by simp only [resolutionBoundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hx, y', AddEquiv.apply_symm_apply]⟩

theorem resolutionBoundary_exact (n : ℕ) (a : Sheaf.H (R.cycles (n+1)) 0) :
    resolutionBoundary R hR hac n a = 0 ↔
      ∃ x : Sheaf.H (R.X n) 0, Sheaf.H.map (R.toCycles n (n+1)) 0 x = a := by
  let h := resolutionCycleShortExact R hR n
  constructor
  · intro ha
    apply Sheaf.H.longSequence_exact₃ h a rfl
    apply (resolutionShiftToZero R hR hac n 0).injective
    simpa [resolutionBoundary] using ha
  · rintro ⟨x,rfl⟩
    have e := congrArg (fun f : AddCommGrpCat.of (Sheaf.H (R.X n) 0) ⟶
      AddCommGrpCat.of (Sheaf.H (R.cycles n) 1) ↦ f x)
      ((Sheaf.H.longSequence_exact h 0 1 rfl).zero 1)
    change Sheaf.H.δ h 0 1 rfl (Sheaf.H.map (R.toCycles n (n+1)) 0 x) = 0 at e
    simp [resolutionBoundary, e]

theorem resolutionBoundary_natural (f : R ⟶ R') (n : ℕ)
    (x : Sheaf.H (R.cycles (n+1)) 0) :
    resolutionBoundary R' hR' hac' n (Sheaf.H.map (cyclesMap f (n+1)) 0 x) =
      Sheaf.H.map (cyclesMap f 0) (shiftDegree n 0) (resolutionBoundary R hR hac n x) := by
  simp only [resolutionBoundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have e := Sheaf.H.δ_naturality 0 1 rfl
    (resolutionCycleShortExact R hR n) (resolutionCycleShortExact R' hR' n)
    (resolutionCycleShortMap R f n) x
  change Sheaf.H.δ (resolutionCycleShortExact R' hR' n) 0 1 rfl
    (Sheaf.H.map (cyclesMap f (n+1)) 0 x) =
      Sheaf.H.map (cyclesMap f n) 1 (Sheaf.H.δ (resolutionCycleShortExact R hR n) 0 1 rfl x) at e
  rw [e]
  exact resolutionShiftToZero_natural R hR hac hR' hac' f n 0 _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
