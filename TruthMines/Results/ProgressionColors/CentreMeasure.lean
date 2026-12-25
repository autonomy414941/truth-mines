/-
Adapted from Danil Pokulevskii, E160Upper/CentreMeasure.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.CentreProbability
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
For a finite family of measurable sets, replace a finite positive measure by
its exact law on the realized membership patterns.  Each pattern has an
actual point representative.  This makes the product-space argument finite,
without discretization error.  For the centres, the reference measure is
Haar measure on a sufficiently large closed ball.
-/

@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Set Metric
namespace TruthMines.Results.ProgressionColors.Centres

lemma finite_model {ι E : Type} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (S : ι → Set E) (hS : ∀ i, MeasurableSet (S i)) :
    ∃ (α : Type) (_ : Fintype α) (p : Law α) (point : α → E),
      ∀ i, p.pr (fun a => point a ∈ S i) = μ.real (S i) / μ.real univ := by
  let F : E → (ι → Bool) := fun z i => if z ∈ S i then true else false
  let α := ↥(range F)
  let G : E → α := rangeFactorization F
  have hf : Measurable F := Measurable.of_eval fun i =>
    Measurable.ite (hS i) measurable_const measurable_const
  have hg : Measurable G := hf.subtype_mk
  let point : α → E := Function.surjInv (rangeFactorization_surjective (f:=F))
  have hg' (a : α) : G (point a) = a := Function.surjInv_eq _ _
  let w : α → ℝ := fun a => μ.real (G ⁻¹' {a}) / μ.real univ
  have mass (A : α → Prop) : (∑ a, w a * if A a then 1 else 0) =
      μ.real {z | A (G z)} / μ.real univ := by
    let V : α → Set E := fun a => if A a then G ⁻¹' {a} else ∅
    have hV : {z | A (G z)} = ⋃ a, V a := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        exact ⟨G z, by simp [V,h]⟩
      · rintro ⟨a,ha⟩
        by_cases h : A a
        · have hz : G z = a := by simpa [V,h] using ha
          rwa [hz]
        · simp [V,h] at ha
    have hv (a : α) : MeasurableSet (V a) := by
      unfold V
      split
      · exact (measurableSet_singleton a).preimage hg
      · exact MeasurableSet.empty
    have hd : Pairwise (Function.onFun Disjoint V) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro z ha hb
      by_cases h : A a <;> by_cases k : A b <;> simp [V,h,k] at ha hb
      exact hab (ha.symm.trans hb)
    rw [hV, measureReal_iUnion_fintype hd hv, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : A a <;> simp [w,V,h]
  have hw : ∑ a, w a = 1 := by simpa [hμ.ne'] using mass (fun _ => True)
  let p : Law α := ⟨w,fun _ => div_nonneg measureReal_nonneg hμ.le,hw⟩
  refine ⟨α,inferInstance,p,point,fun i => ?_⟩
  have he : {z | point (G z) ∈ S i} = S i := by
    ext z
    have hz : F (point (G z)) i = F z i := congrArg (fun a : α => a.val i) (hg' (G z))
    by_cases h : point (G z) ∈ S i <;> by_cases h' : z ∈ S i <;> simp [F,h,h'] at hz ⊢
  exact (mass (fun a => point a ∈ S i)).trans (by rw [he])

variable {X E : Type} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ}

lemma ball_model (u : X → Fin m → E) {ri r R : ℝ} (hdim : Module.finrank ℝ E = n)
    (hri : 0 < ri) (hir : ri ≤ r) (hrR : r ≤ R) :
    ∃ (α : Type) (_ : Fintype α) (p : Law α) (point : α → E) (a : ℝ), 0 < a ∧ a ≤ 1 ∧
      (∀ x j, p.pr (fun b => dist (u x j) (point b) ≤ r) = a) ∧
      (∀ x j, p.pr (fun b => dist (u x j) (point b) ≤ ri) = a*(ri/r)^n) ∧
      (∀ x j, p.pr (fun b => dist (u x j) (point b) ≤ R) = a*(R/r)^n) := by
  let localSpace : MeasurableSpace E := borel E
  let localBorel : BorelSpace E := ⟨rfl⟩
  let localInstance := FiniteDimensional.proper_real E
  let μ : Measure E := Measure.addHaar
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i : X × Fin m => u i.1 i.2)).isBounded.subset_closedBall (0:E)
  let t := R + |d|
  let S := closedBall (0:E) t
  have hr : 0 < r := hri.trans_le hir
  have hR : 0 < R := hr.trans_le hrR
  have ht : 0 < t := by unfold t; positivity
  have hS (x : X) (j : Fin m) : closedBall (u x j) R ⊆ S := by
    intro z hz
    have hu : dist (u x j) 0 ≤ d := hd ⟨(x,j),rfl⟩
    exact (dist_triangle z (u x j) 0).trans (add_le_add (mem_closedBall.mp hz) (hu.trans (le_abs_self d)))
  have hs : 0 < μ.real S := ENNReal.toReal_pos (measure_closedBall_pos μ _ ht).ne'
    measure_closedBall_lt_top.ne
  let ν := μ.restrict S
  have hν : ν.real univ = μ.real S := by simp [ν,measureReal_restrict_apply]
  have finiteMeasure : IsFiniteMeasure ν := by
    constructor
    simpa [ν,S] using (measure_closedBall_lt_top (μ:=μ) (x:=(0:E)) (r:=t))
  let I := X × Fin m × Fin 3
  let ρ : Fin 3 → ℝ := fun i => if i = 0 then r else if i = 1 then ri else R
  let U : I → Set E := fun i => closedBall (u i.1 i.2.1) (ρ i.2.2)
  obtain ⟨α,hα,p,point,hp⟩ := finite_model ν (hν.symm ▸ hs) U (fun _ => measurableSet_closedBall)
  let V := μ.real (ball (0:E) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  let a := r^n * V / μ.real S
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    apply (div_le_one hs).mpr
    have hi : closedBall (0:E) r ⊆ S :=
      closedBall_subset_closedBall (hrR.trans (le_add_of_nonneg_right (abs_nonneg d)))
    have hh := measureReal_mono (μ:=μ) hi measure_closedBall_lt_top.ne
    rw [μ.addHaar_real_closedBall _ hr.le,hdim] at hh
    exact hh
  have hprob (x : X) (j : Fin m) (i : Fin 3) (eps : ℝ) (he : ρ i = eps)
      (he0 : 0 < eps) (heR : eps ≤ R) :
      p.pr (fun b => dist (u x j) (point b) ≤ eps) = a * (eps/r)^n := by
    have hi := hp (x,j,i)
    change p.pr (fun b => point b ∈ closedBall (u x j) (ρ i)) =
       ν.real (closedBall (u x j) (ρ i)) / ν.real univ at hi
    rw [he,hν,measureReal_restrict_apply measurableSet_closedBall,
      inter_eq_left.mpr ((closedBall_subset_closedBall heR).trans (hS x j)),
      μ.addHaar_real_closedBall _ he0.le,hdim] at hi
    have heq : (fun b => dist (u x j) (point b) ≤ eps) =
        (fun b => point b ∈ closedBall (u x j) eps) := by
      funext b; rw [mem_closedBall,dist_comm]
    rw [heq,hi]
    change eps^n * V / μ.real S = _
    unfold a
    rw [div_pow]
    field_simp
  refine ⟨α,hα,p,point,a,ha,ha',fun x j => ?_,fun x j => ?_,fun x j => ?_⟩
  · simpa [hr.ne'] using hprob x j 0 r rfl hr hrR
  · exact hprob x j 1 ri rfl hri (hir.trans hrR)
  · exact hprob x j 2 R rfl hR le_rfl

end TruthMines.Results.ProgressionColors.Centres
