module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.TimeZeroReconstruction
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickSpecification

/-! # Identifying ordered transfer coefficients with the raw Wilson measure samples -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open scoped BigOperators

private theorem sum_prefix {n : ℕ} (c : Fin n → ℤ) (i : Fin n) :
    (∑ j ∈ Finset.Iic i, c j) = ∑ j, if j ≤ i then c j else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

private theorem clock_first {n : ℕ} (d : Fin (n+1) → ℕ) :
    (∑ j ∈ Finset.Iic (0:Fin (n+1)), ((d j+1:ℕ):ℤ)) = ((d 0+1:ℕ):ℤ) := by
  rw [sum_prefix,Fin.sum_univ_succ]
  simp

private theorem clock_next {n : ℕ} (d : Fin (n+1) → ℕ) (i : Fin n) :
    (∑ j ∈ Finset.Iic i.succ, ((d j+1:ℕ):ℤ)) =
      ((d 0+1:ℕ):ℤ) + ∑ j ∈ Finset.Iic i, ((d j.succ+1:ℕ):ℤ) := by
  rw [sum_prefix,Fin.sum_univ_succ,sum_prefix]
  simp

private theorem vector_fin_eq_list {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (π : A → H →L[ℂ] H) (Ω : H) (n : ℕ) (fields : Fin n → A)
    (d : Fin n → ℕ) :
    wordVector (fun (k : ℕ) x => (T^(k+1)) x) Ω n (fun i => π (fields i)) d =
      operatorWord π T Ω (List.ofFn (fun i => (d i+1,fields i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change (T^(d 0+1)) (π (fields 0) (wordVector _ Ω n _ (fun i => d i.succ))) = _
    rw [ih (fun i => fields i.succ) (fun i => d i.succ)]
    rfl

private theorem product_fin_eq_list {N : ℕ} (n : ℕ) (fields : Fin n → TimeZero.algebra (SUN N))
    (d : Fin n → ℕ) (t : ℕ) (u : InfiniteGaugeConfig N) :
    productAt (fun f : TimeZero.algebra (SUN N) => f.val) (fun k => translate (k:ℤ))
      t (List.ofFn (fun i => (d i+1,fields i))) u =
    ∏ i, (fields i).val (translate ((t:ℤ)+∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) := by
  induction n generalizing t with
  | zero => simp [productAt]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    change (fields 0).val (translate ((t+(d 0+1):ℕ):ℤ) u) *
      productAt _ _ (t+(d 0+1)) (List.ofFn (fun i : Fin n => (d i.succ+1,fields i.succ))) u = _
    rw [ih (fun i => fields i.succ) (fun i => d i.succ) (t+(d 0+1)),clock_first]
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    have hclock := clock_next d i
    push_cast at hclock
    rw [hclock]
    ring

/-- The samples are measured at the actual cumulative Euclidean times; `A`
acts on the original Hilbert space and is supplied by the time-zero theorem. -/
theorem wilson_integer_insertion_fields {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ))
    (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let H := (measureData hμ).space.PhysicalHilbert
    let T := (measureStep hμ).forward.transfer
    let Ω := localQ hμ (vacuumObservable (SUN N))
    ∃ A : Fin n → H →L[ℂ] H,
      (∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
        w.val = f i * v.val ∧ A i (localQ hμ v) = localQ hμ w) ∧
      (∀ i, ‖A i‖ ≤ ‖f i‖) ∧
      ∀ d : Fin n → ℕ, inner ℂ Ω (wordVector (fun (k : ℕ) x => (T^(k+1)) x) Ω n A d) =
        ∫ u, ∏ i, f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _) := by
  let fs (i : Fin n) : TimeZero.algebra (SUN N) := ⟨f i,hf i,hf0 i⟩
  have ex := wilson_time_zero_npoint_reconstruction N β μ hμ
  refine Exists.elim ex ?_
  intro π hp
  let A := fun i => π (fs i)
  refine ⟨A,?_,?_,?_⟩
  · intro i v
    exact ⟨TimeZero.multiplyFuture (fs i) v,rfl,hp.1.1 (fs i) v⟩
  · intro i
    exact (hp.1.2.2.1 (fs i) ‖f i‖ (norm_nonneg _)).mpr
      (Filter.Eventually.of_forall (f i).norm_coe_le_norm)
  · intro d
    let T := (measureStep hμ).forward.transfer
    let Ω := localQ hμ (vacuumObservable (SUN N))
    have hw := hp.1.2.2.2 (List.ofFn fun i => (d i+1,fs i))
    calc
      _ = inner ℂ Ω (operatorWord (fun p => π p) T Ω (List.ofFn (fun i => (d i+1,fs i)))) :=
        congrArg (inner ℂ Ω) (vector_fin_eq_list T (fun p => π p) Ω n fs d)
      _ = _ := hw.trans (by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u
        simpa only [Nat.cast_zero, zero_add] using product_fin_eq_list n fs d 0 u)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
