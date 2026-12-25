module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.PolymerMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.GrowthBound
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Convergence

/-! # A uniform convergent complex Wilson strong-coupling expansion

This is the Kotecký--Preiss condition for the genuine occupied-face
activities of the four-dimensional SU(N) Wilson partition. It uses
the already verified general abstract-polymer convergence theorem,
with an explicit common complex disk independent of rank and volume.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- A conservative explicit uniform strong-coupling radius. The weights
used here obey ‖f_p‖ ≤ 4‖β‖; 421 = 20²+21. -/
def strongCouplingRadius : ℝ := min (1/2) (1/(1684*Real.exp 2))

theorem strongCouplingRadius_pos : 0<strongCouplingRadius :=
  lt_min (by norm_num) (by positivity)

theorem strongCouplingRadius_le_half : strongCouplingRadius≤1/2 := min_le_left _ _

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

private theorem smallWeight (β : ℂ) (hβ : ‖β‖≤strongCouplingRadius) :
    421*(4*‖β‖*Real.exp 2)≤1 := by
  have hb := hβ.trans (show strongCouplingRadius≤1/(1684*Real.exp 2) from min_le_right _ _)
  have h := (le_div_iff₀ (by positivity : 0<1684*Real.exp 2)).mp hb
  nlinarith

/-- Degree-controlled weighted Kotecký--Preiss criterion for actual
connected face sets. The two exponential rates may differ. This is
the quantitative rooted-count criterion also used for marked
local observables. -/
theorem weighted_kp_condition_of_rate (q a d : ℝ) (hq : 0≤q)
    (hSmall : (20:ℝ)^2*(q*Real.exp (a+d))<1)
    (hRate : (400*a+21)*(q*Real.exp (a+d))≤a)
    (w : FacePolymer L→ℂ)
    (hw : ∀ P,‖w P‖ ≤ q^P.val.card) :
    KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖w P‖*Real.exp (d*(P.val.card:ℝ)))
      (fun P=> a*(P.val.card:ℝ)) := by
  classical
  let r := q*Real.exp (a+d)
  have hr : 0≤r := by positivity
  have hAct (P : FacePolymer L) :
      ‖‖w P‖*Real.exp (d*(P.val.card:ℝ))‖*Real.exp (a*(P.val.card:ℝ))≤r^P.val.card := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,←Real.exp_add]
    have he : Real.exp (d*(P.val.card:ℝ)+a*(P.val.card:ℝ))=(Real.exp (a+d))^P.val.card := by
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hw P) (by positivity)).trans_eq (by rw [←mul_pow])
  intro P F hF
  let I := Finset.univ.filter (fun Q : FacePolymer L=>Q=P ∨ (incompatGraph (faceGraph L)).Adj P Q)
  have hSub : F⊆I := fun Q hQ=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF Q hQ⟩
  calc
    _≤∑ Q∈F,r^Q.val.card := Finset.sum_le_sum fun Q _=>hAct Q
    _≤∑ Q∈I,r^Q.val.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>pow_nonneg hr _)
    _≤((20:ℝ)+1)*(P.val.card:ℝ)*r/(1-(20:ℝ)^2*r) :=
      by
        have hh := incompatible_weight_sum_le (faceGraph L) 20 (fun p=>degree_face_le p) P r hr hSmall
        norm_num only [Nat.cast_ofNat] at hh
        convert hh using 1 <;> congr 1
        all_goals try norm_num
        ext Q
        simp [I]
    _≤a*(P.val.card:ℝ) := by
      apply (div_le_iff₀ (by linarith [show (20:ℝ)^2*r<1 from hSmall])).mpr
      have hh := mul_le_mul_of_nonneg_right (show (400*a+21)*r≤a from hRate)
        (Nat.cast_nonneg (α:=ℝ) P.val.card)
      nlinarith

theorem weighted_kp_condition_of_bound (β : ℂ) (hβ : ‖β‖≤strongCouplingRadius)
    (w : FacePolymer L→ℂ)
    (hw : ∀ P,‖w P‖ ≤ (4*‖β‖)^P.val.card) :
    KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖w P‖*Real.exp (P.val.card:ℝ))
      (fun P=> (P.val.card:ℝ)) := by
  have h := smallWeight β hβ
  have hSmall : (20:ℝ)^2*(4*‖β‖*Real.exp ((1:ℝ)+1))<1 := by
    have hh : 0≤4*‖β‖*Real.exp 2 := by positivity
    norm_num at ⊢
    linarith
  have hRate : (400*(1:ℝ)+21)*(4*‖β‖*Real.exp ((1:ℝ)+1))≤1 := by
    norm_num
    exact h
  simpa only [one_mul] using
    weighted_kp_condition_of_rate (4*‖β‖) 1 1 (by positivity) hSmall hRate w hw

theorem wilson_weighted_kp_condition {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) :
    KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=> (P.val.card:ℝ)) :=
  weighted_kp_condition_of_bound β hβ _ (fun P=>
    norm_occupiedActivity_le hN β (hβ.trans strongCouplingRadius_le_half) P.val)

set_option maxHeartbeats 1200000 in
/-- The exact Kotecký--Preiss conclusions for this actual Wilson model:
nonvanishing, absolutely convergent cluster logarithm on every finite
face domain, and the global exponentially weighted touching estimate. -/
theorem wilson_kotecky_preiss_of_condition {N : ℕ} (β : ℂ) (aRate : ℝ)
    (hk : KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=>aRate*(P.val.card:ℝ))) :
    let G := incompatGraph (faceGraph L)
    let w := fun P : FacePolymer L=>occupiedActivity N β P.val
    let a := fun P : FacePolymer L=>aRate*(P.val.card:ℝ)
    let d := fun P : FacePolymer L=>(P.val.card:ℝ)
    (∀ Λ : Finset (FacePolymer L),polymerPartition G Λ w≠0 ∧
      Summable (fun c : clustersIn (Λ : Set (FacePolymer L))=>‖polymerClusterWeight G w c‖) ∧
      Complex.exp (∑' c : clustersIn (Λ : Set (FacePolymer L)),polymerClusterWeight G w c)=
        polymerPartition G Λ w) ∧
    ∀ P : FacePolymer L,
      Summable (fun c : {c : Σ n,Fin n→FacePolymer L // ∃ i,c.2 i=P ∨ G.Adj P (c.2 i)}=>
        ‖polymerClusterWeight G w c‖*Real.exp (∑ i,d (c.1.2 i))) ∧
      ∑' c : {c : Σ n,Fin n→FacePolymer L // ∃ i,c.2 i=P ∨ G.Adj P (c.2 i)},
        ‖polymerClusterWeight G w c‖*Real.exp (∑ i,d (c.1.2 i))≤a P := by
  dsimp only
  let G := incompatGraph (faceGraph L)
  let w := fun P : FacePolymer L=>occupiedActivity N β P.val
  let a := fun P : FacePolymer L=>aRate*(P.val.card:ℝ)
  let d := fun P : FacePolymer L=>(P.val.card:ℝ)
  have h : ∀ x : FacePolymer L,
      Summable (fun y : {y // y=x ∨ G.Adj x y} => ‖‖w y.val‖*Real.exp (d y.val)‖*Real.exp (a y.val)) ∧
      ∑' y : {y // y=x ∨ G.Adj x y},‖‖w y.val‖*Real.exp (d y.val)‖*Real.exp (a y.val)≤a x :=
    koteckyPreissCondition_iff_tsum.mp hk
  have hp (y : FacePolymer L) : ‖‖w y‖*Real.exp (d y)‖*Real.exp (a y)=
      ‖w y‖*Real.exp (a y+d y) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,Real.exp_add,mul_comm (Real.exp (d y))]
  simp_rw [hp] at h
  exact kotecky_preiss (G:=G) (w:=w) (a:=a) (d:=d) (fun _=>Nat.cast_nonneg _) h

/-- The exact Kotecký--Preiss conclusions for this actual Wilson model:
nonvanishing, absolutely convergent cluster logarithm on every finite
face domain, and the global exponentially weighted touching estimate. -/
theorem wilson_kotecky_preiss {N : ℕ} (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤strongCouplingRadius) :
    let G := incompatGraph (faceGraph L)
    let w := fun P : FacePolymer L=>occupiedActivity N β P.val
    let a := fun P : FacePolymer L=>(P.val.card:ℝ)
    (∀ Λ : Finset (FacePolymer L),polymerPartition G Λ w≠0 ∧
      Summable (fun c : clustersIn (Λ : Set (FacePolymer L))=>‖polymerClusterWeight G w c‖) ∧
      Complex.exp (∑' c : clustersIn (Λ : Set (FacePolymer L)),polymerClusterWeight G w c)=
        polymerPartition G Λ w) ∧
    ∀ P : FacePolymer L,
      Summable (fun c : {c : Σ n,Fin n→FacePolymer L // ∃ i,c.2 i=P ∨ G.Adj P (c.2 i)}=>
        ‖polymerClusterWeight G w c‖*Real.exp (∑ i,a (c.1.2 i))) ∧
      ∑' c : {c : Σ n,Fin n→FacePolymer L // ∃ i,c.2 i=P ∨ G.Adj P (c.2 i)},
        ‖polymerClusterWeight G w c‖*Real.exp (∑ i,a (c.1.2 i))≤a P := by
  simpa only [one_mul] using wilson_kotecky_preiss_of_condition (L:=L) β 1
    (by simpa only [one_mul] using wilson_weighted_kp_condition (L:=L) hN β hβ)

abbrev WilsonCluster (L : Fin 4→ℕ) := Σ n,Fin n→FacePolymer L

/-- The standard abstract Ursell weight with the actual Wilson Haar
activities. -/
def wilsonClusterWeight (N : ℕ) (β : ℂ) (c : WilsonCluster L) : ℂ :=
  polymerClusterWeight (incompatGraph (faceGraph L)) (fun P=>occupiedActivity N β P.val) c

/-- The canonical convergent complex logarithm of the genuine partial
Wilson partition, from its cluster expansion. -/
def wilsonClusterLog (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L)) : ℂ :=
  ∑' c : clustersIn (polymersIn (faceGraph L) A : Set (FacePolymer L)),wilsonClusterWeight N β c.val

/-- Exact zero-free disk and absolutely convergent connected logarithm
for the physical Wilson partition on every finite face domain. -/
theorem wilsonClusterLog_correct {N : ℕ} (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤strongCouplingRadius)
    (A : Finset (Plaquette4D L)) :
    complexWilsonPartition N β A≠0 ∧
      Summable (fun c : clustersIn (polymersIn (faceGraph L) A : Set (FacePolymer L))=>
        ‖wilsonClusterWeight N β c.val‖) ∧
      Complex.exp (wilsonClusterLog N β A)=complexWilsonPartition N β A := by
  rw [complexWilsonPartition_eq_polymerPartition]
  exact (wilson_kotecky_preiss (L:=L) hN β hβ).1 _

/-- A single face is a valid connected polymer, even if its activity
happens to vanish. It can serve as an incompatibility witness. -/
def singleFacePolymer (p : Plaquette4D L) : FacePolymer L :=
  ⟨{p},{
    nonempty := ⟨⟨p,by simp⟩⟩
    preconnected := by
      intro u v
      have hu : u.val=p := by simpa using u.property
      have hv : v.val=p := by simpa using v.property
      have he : u=v := Subtype.ext (hu.trans hv.symm)
      subst v
      exact Reachable.refl _ }⟩

def clusterContainsFace (c : WilsonCluster L) (p : Plaquette4D L) : Prop :=
  ∃ i : Fin c.1,p∈(c.2 i).val

def clusterSize (c : WilsonCluster L) : ℕ := ∑ i : Fin c.1,(c.2 i).val.card

private theorem contains_incompatible (c : WilsonCluster L) (p : Plaquette4D L)
    (hp : clusterContainsFace c p) :
    ∃ i,c.2 i=singleFacePolymer p ∨ (incompatGraph (faceGraph L)).Adj (singleFacePolymer p) (c.2 i) := by
  obtain ⟨i,hi⟩ := hp
  refine ⟨i,?_⟩
  by_cases he : c.2 i=singleFacePolymer p
  · exact Or.inl he
  · exact Or.inr ⟨(fun hh=>he hh.symm),fun h=>Finset.disjoint_left.mp h.1 (by simp [singleFacePolymer]) hi⟩

/-- Uniform exponential norm majorant over every connected cluster
touching one specified actual plaquette. The bound is independent of
the finite volume and rank. -/
theorem touching_cluster_weighted_bound_of_condition {N : ℕ} (β : ℂ) (aRate : ℝ)
    (hk : KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=>aRate*(P.val.card:ℝ))) (p : Plaquette4D L) :
    Summable (fun c : {c : WilsonCluster L // clusterContainsFace c p}=>
      ‖wilsonClusterWeight N β c.val‖*Real.exp (clusterSize c.val:ℝ)) ∧
    ∑' c : {c : WilsonCluster L // clusterContainsFace c p},
      ‖wilsonClusterWeight N β c.val‖*Real.exp (clusterSize c.val:ℝ)≤aRate := by
  classical
  let P := singleFacePolymer p
  let G := incompatGraph (faceGraph L)
  let W := fun c : WilsonCluster L=>‖wilsonClusterWeight N β c‖*Real.exp (clusterSize c:ℝ)
  obtain ⟨hS,hB⟩ := (wilson_kotecky_preiss_of_condition (L:=L) β aRate hk).2 P
  let R := {c : WilsonCluster L // clusterContainsFace c p}
  let I := {c : WilsonCluster L // ∃ i,c.2 i=P ∨ G.Adj P (c.2 i)}
  let e : R ↪ I :=
    { toFun := fun c=>⟨c.val,contains_incompatible c.val p c.property⟩
      inj' := fun x y h=>Subtype.ext (congrArg (fun z : I=>z.val) h) }
  have hS' : Summable (fun c : I=>W c.val) := by
    simpa only [W,wilsonClusterWeight,clusterSize,Nat.cast_sum] using hS
  have hB' : ∑' c : I,W c.val≤aRate := by
    have hB0 : ∑' c : I,W c.val≤aRate*(P.val.card:ℝ) := by
      simpa only [W,wilsonClusterWeight,clusterSize,Nat.cast_sum] using hB
    exact hB0.trans_eq (by simp [P,singleFacePolymer])
  have hFin (A : Finset R) : ∑ c∈A,W c.val≤aRate := by
    have he := (hS'.sum_le_tsum (A.map e) (fun _ _=>by
      dsimp [W]; positivity)).trans hB'
    rw [Finset.sum_map] at he
    exact he
  have hs : Summable (fun c : R=>W c.val) :=
    summable_of_sum_le (fun c=>by dsimp [W]; positivity) hFin
  exact ⟨hs,hs.tsum_le_of_sum_le hFin⟩

/-- Uniform exponential norm majorant over every connected cluster
touching one specified actual plaquette. The bound is independent of
the finite volume and rank. -/
theorem touching_cluster_weighted_bound {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) (p : Plaquette4D L) :
    Summable (fun c : {c : WilsonCluster L // clusterContainsFace c p}=>
      ‖wilsonClusterWeight N β c.val‖*Real.exp (clusterSize c.val:ℝ)) ∧
    ∑' c : {c : WilsonCluster L // clusterContainsFace c p},
      ‖wilsonClusterWeight N β c.val‖*Real.exp (clusterSize c.val:ℝ)≤1 :=
  touching_cluster_weighted_bound_of_condition β 1
    (by simpa only [one_mul] using wilson_weighted_kp_condition (L:=L) hN β hβ) p

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
