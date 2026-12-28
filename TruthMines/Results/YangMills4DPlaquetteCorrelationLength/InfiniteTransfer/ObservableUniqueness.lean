module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableEquivalence
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ObservableUniquenessSpecification
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.TimeZeroReconstruction

/-! # Observable transfer theories identified from genuine Wilson measure samples -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ObservableReconstruction
open scoped BigOperators

private theorem vector_as_list {F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : F → H →L[ℂ] H) (T : H →L[ℂ] H) (Ω : H) (fs : List F) :
    word (fun f => T*π f) Ω fs = operatorWord π T Ω (fs.map fun f => (1,f)) := by
  induction fs with
  | nil => simp [word,operatorWord]
  | cons f fs ih =>
    rw [word_cons]
    simp only [List.map_cons,operatorWord,pow_one]
    exact congrArg (fun x => T (π f x)) ih

private theorem consecutive_path {N : ℕ} (n : ℕ) (f : Fin n → TimeZero.algebra (SUN N))
    (t : ℕ) (u : InfiniteGaugeConfig N) :
    productAt (fun a : TimeZero.algebra (SUN N) => a.val) (fun k => translate (k:ℤ))
      t (List.ofFn fun i => (1,f i)) u =
    ∏ i, (f i).val (translate ((t+i.val+1:ℕ):ℤ) u) := by
  induction n generalizing t with
  | zero => simp [productAt]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    change (f 0).val (translate ((t+1:ℕ):ℤ) u) *
      productAt _ _ (t+1) (List.ofFn fun i : Fin n => (1,f i.succ)) u = _
    rw [ih (fun i => f i.succ) (t+1)]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    omega

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

private theorem observed_sample (hμ : IsEvenTimePeriodicLimit N β μ)
    (π : TimeZero.algebra (SUN N) →⋆ₐ[ℂ]
      ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert))
    (hw : ∀ w, inner ℂ (localQ hμ (vacuumObservable (SUN N)))
      (operatorWord (fun f => π f) (measureStep hμ).forward.transfer
        (localQ hμ (vacuumObservable (SUN N))) w) =
      ∫ u, productAt (fun a : TimeZero.algebra (SUN N) => a.val) (fun k => translate (k:ℤ)) 0 w u ∂(μ : Measure _))
    (n : ℕ) (f : Fin n → TimeZero.algebra (SUN N)) :
    let Ω := localQ hμ (vacuumObservable (SUN N))
    inner ℂ Ω (word (fun a => (measureStep hμ).forward.transfer * π a) Ω (List.ofFn f)) =
      ∫ u, ∏ i, (f i).val (translate ((i.val+1:ℕ):ℤ) u) ∂(μ : Measure _) := by
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  calc
    _ = inner ℂ Ω (operatorWord (fun a => π a) T Ω ((List.ofFn f).map fun a => (1,a))) :=
      congrArg (inner ℂ Ω) (vector_as_list (fun a => π a) T Ω _)
    _ = _ := (hw _).trans (by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      simpa only [List.map_ofFn,Function.comp_def,Nat.zero_add] using consecutive_path n f 0 u)

/-- At arbitrary coupling, equality of all measured consecutive-time slice
products fixes the observable sector, vacuum, transfer and all raw compressed
field operators up to unique unitary equivalence. -/
theorem wilson_observable_sector_unique : WilsonObservableSectorUniqueness := by
  intro N β γ μ ν hμ hν
  refine ⟨TimeZero.algebra (SUN N),fun _ => Iff.rfl,?_⟩
  refine Exists.elim (wilson_time_zero_npoint_reconstruction N β μ hμ) ?_
  intro π hπ
  refine Exists.elim (wilson_time_zero_npoint_reconstruction N γ ν hν) ?_
  intro ρ hρ
  refine ⟨π,ρ,fun f v => ⟨TimeZero.multiplyFuture f v,rfl,hπ.1.1 f v,hρ.1.1 f v⟩,?_⟩
  let T := (measureStep hμ).forward.transfer
  let V := (measureStep hν).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  let Ξ := localQ hν (vacuumObservable (SUN N))
  have hΩ : T Ω = Ω := (transfer_localQ hμ (vacuumObservable (SUN N))).trans
    (congrArg (localQ hμ) forwardObservable_vacuum)
  have hΞ : V Ξ = Ξ := (transfer_localQ hν (vacuumObservable (SUN N))).trans
    (congrArg (localQ hν) forwardObservable_vacuum)
  refine ⟨sector_eq_sampled_sector T (fun f => π f) Ω
    (measureStep hμ).forward.isSelfAdjoint_transfer hΩ π.map_one,
    sector_eq_sampled_sector V (fun f => ρ f) Ξ
      (measureStep hν).forward.isSelfAdjoint_transfer hΞ ρ.map_one,?_⟩
  intro he
  apply unitary_of_consecutive_samples T (fun f => π f) Ω V (fun f => ρ f) Ξ
    (measureStep hμ).forward.isSelfAdjoint_transfer hΩ
    (measureStep hν).forward.isSelfAdjoint_transfer hΞ π.map_one ρ.map_one (map_star π) (map_star ρ)
  intro w
  simpa only [List.ofFn_get] using
    (observed_sample hμ π hπ.1.2.2.2 w.length w.get).trans
      ((he w.length w.get).trans (observed_sample hν ρ hρ.1.2.2.2 w.length w.get).symm)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
