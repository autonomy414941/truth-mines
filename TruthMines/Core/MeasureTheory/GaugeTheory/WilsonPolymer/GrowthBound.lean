module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ConnectedPartition
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Uniform rooted counting of actual connected polymers, using the
existing exact rooted tours, followed by a geometric incompatibility
sum for the abstract polymer convergence criterion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem exists_polymer_tour (P : ConnectedPolymer G) {r : V} (hr : r∈P.val) :
    ∃ w : G.Walk r r,w.length=2*(P.val.card-1) ∧ w.support.toFinset=P.val := by
  classical
  let A := P.val
  let H := G.induce (A : Set V)
  let v : A := ⟨r,hr⟩
  have hAll : Finset.univ.filter (H.Reachable v)=Finset.univ := by
    ext x
    simp [show H.Reachable v x from P.property.preconnected v x]
  have hCard : (Finset.univ.filter (H.Reachable v)).card=A.card := by
    rw [hAll,Finset.card_univ]
    change Fintype.card (↥A)=A.card
    exact Fintype.card_coe A
  have hApos : 0<A.card := Finset.card_pos.mpr (polymer_nonempty G P)
  obtain ⟨w,hw,hS⟩ := exists_rooted_tour H v (A.card-1) (by rw [hCard]; omega)
  let emb : H ↪g G := ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
  let z := w.map emb.toHom
  have hSupp : z.support.toFinset=w.support.toFinset.image Subtype.val := by
    ext x
    simp [z,Walk.support_map,emb]
  have hsub : z.support.toFinset⊆A := by
    rw [hSupp]
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hcz : z.support.toFinset.card=A.card := by
    rw [hSupp,Finset.card_image_of_injective _ Subtype.val_injective,hS]
    omega
  exact ⟨z,by simpa [z] using hw,Finset.eq_of_subset_of_card_le hsub hcz.ge⟩

def rootedPolymers (r : V) : Finset (ConnectedPolymer G) := Finset.univ.filter (fun P=>r∈P.val)

def rootedPolymersOfSize (r : V) (n : ℕ) : Finset (ConnectedPolymer G) :=
  (rootedPolymers G r).filter (fun P=>P.val.card=n)

/-- Connected rooted n-face sets have no factorial counting loss:
each is the support of an actual closed tour of length 2(n-1). -/
theorem card_rootedPolymersOfSize_le [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ r,G.degree r≤D) (r : V) (n : ℕ) :
    (rootedPolymersOfSize G r n).card≤D^(2*(n-1)) := by
  classical
  let F := rootedPolymersOfSize G r n
  have hs : F.image Subtype.val⊆(G.finsetWalkLength (2*(n-1)) r r).image (fun w=>w.support.toFinset) := by
    intro A hA
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hr,hc⟩ : r∈P.val ∧ P.val.card=n := by simpa [F,rootedPolymersOfSize,rootedPolymers] using hP
    obtain ⟨w,hw,hS⟩ := exists_polymer_tour G P hr
    exact Finset.mem_image.mpr ⟨w,SimpleGraph.mem_finsetWalkLength_iff.mpr (by rwa [hc] at hw),hS⟩
  calc
    F.card=(F.image Subtype.val).card := (Finset.card_image_of_injective F Subtype.val_injective).symm
    _≤_ := Finset.card_le_card hs
    _≤_ := Finset.card_image_le
    _≤_ := walk_count_le G D hD _ _ _

/-- Sum of the positive exponential size weights of all polymers
containing a specified root. It is bounded uniformly in the ambient
finite graph by the exact geometric majorant. -/
theorem rooted_weight_sum_le [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ r,G.degree r≤D) (r : V) (q : ℝ) (hq : 0≤q)
    (hSmall : (D:ℝ)^2*q<1) :
    ∑ P∈rootedPolymers G r,q^P.val.card≤q/(1-(D:ℝ)^2*q) := by
  classical
  let F := rootedPolymers G r
  let M := Fintype.card V
  have hMaps : ∀ P∈F,P.val.card-1∈Finset.range M := by
    intro P hp
    have h₀ := Finset.card_pos.mpr (polymer_nonempty G P)
    have h₁ : P.val.card≤M := Finset.card_le_univ _
    exact Finset.mem_range.mpr (by omega)
  have he (n : ℕ) :
      F.filter (fun P=>P.val.card-1=n)=rootedPolymersOfSize G r (n+1) := by
    ext P
    have hp := Finset.card_pos.mpr (polymer_nonempty G P)
    simp only [F,rootedPolymersOfSize,Finset.mem_filter]
    constructor <;> rintro ⟨hroot,hsize⟩ <;> exact ⟨hroot,by omega⟩
  rw [←Finset.sum_fiberwise_of_maps_to hMaps (fun P=>q^P.val.card)]
  calc
    _=∑ n∈Finset.range M,(rootedPolymersOfSize G r (n+1)).card*q^(n+1) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [he n]
      have hcard (P : ConnectedPolymer G) (hP : P∈rootedPolymersOfSize G r (n+1)) :
          P.val.card=n+1 := (Finset.mem_filter.mp hP).2
      rw [Finset.sum_congr (rfl : rootedPolymersOfSize G r (n+1)=_) (fun P hP=>by rw [hcard P hP])]
      simp
    _≤∑ n∈Finset.range M,(D:ℝ)^(2*n)*q^(n+1) := by
      apply Finset.sum_le_sum
      intro n hn
      have hc := card_rootedPolymersOfSize_le G D hD r (n+1)
      simp only [Nat.add_sub_cancel] at hc
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hq _)
    _=∑ n∈Finset.range M,q*((D:ℝ)^2*q)^n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [pow_mul,pow_succ,mul_pow]
      ring
    _≤_ := by
      rw [←Finset.mul_sum,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hq
      rw [←tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg _) hq) hSmall]
      exact (summable_geometric_of_lt_one (mul_nonneg (sq_nonneg _) hq) hSmall).sum_le_tsum _
        (fun n _=>pow_nonneg (mul_nonneg (sq_nonneg _) hq) _)

/-- Closed neighbor set of a finite occupied support. -/
def closedNeighborSet [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion fun p=>insert p (G.neighborFinset p)

theorem card_closedNeighborSet [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ r,G.degree r≤D) (S : Finset V) :
    (closedNeighborSet G S).card≤(D+1)*S.card := by
  rw [closedNeighborSet]
  calc
    _≤∑ p∈S,(insert p (G.neighborFinset p)).card := Finset.card_biUnion_le
    _≤∑ _p∈S,(D+1) := Finset.sum_le_sum fun p _=>
      (Finset.card_insert_le p (G.neighborFinset p)).trans (Nat.add_le_add_right (hD p) 1)
    _=_ := by simp [mul_comm]

private theorem incompatible_touches [DecidableRel G.Adj] (P Q : ConnectedPolymer G)
    (h : Q=P ∨ (incompatGraph G).Adj P Q) :
    ∃ r∈closedNeighborSet G P.val,r∈Q.val := by
  rcases h with hEq|h
  · subst Q
    obtain ⟨p,hp⟩ := polymer_nonempty G P
    exact ⟨p,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_self _ _⟩,hp⟩
  · have hN := h.2
    rw [separated] at hN
    by_cases hd : Disjoint P.val Q.val
    · have ha : ∃ p∈P.val,∃ q∈Q.val,G.Adj p q := by
        by_contra! hNo
        exact hN ⟨hd,hNo⟩
      obtain ⟨p,hp,q,hq,hAdj⟩ := ha
      exact ⟨q,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_of_mem
        ((G.mem_neighborFinset p q).mpr hAdj)⟩,hq⟩
    · rw [Finset.disjoint_left] at hd
      push_neg at hd
      obtain ⟨p,hp,hq⟩ := hd
      exact ⟨p,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_self _ _⟩,hq⟩

/-- Charge each connected polymer in a family to a root which it
contains. The resulting bound uses the actual connected-set
geometric enumeration, with no factorial loss. -/
theorem weight_sum_le_of_touches [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ r,G.degree r≤D) (F : Finset (ConnectedPolymer G)) (R : Finset V)
    (hTouch : ∀ Q∈F,∃ r∈R,r∈Q.val) (q : ℝ) (hq : 0≤q) (hSmall : (D:ℝ)^2*q<1) :
    ∑ Q∈F,q^Q.val.card≤(R.card:ℝ)*(q/(1-(D:ℝ)^2*q)) := by
  classical
  let w (Q : ConnectedPolymer G) := q^Q.val.card
  have hw (Q : ConnectedPolymer G) : 0≤w Q := pow_nonneg hq _
  have hCharge (Q : ConnectedPolymer G) (hQ : Q∈F) :
      w Q≤∑ v∈R,if v∈Q.val then w Q else 0 := by
    obtain ⟨r,hr,hrQ⟩ := hTouch Q hQ
    have h := Finset.single_le_sum (f:=fun v=>if v∈Q.val then w Q else 0)
      (fun v _=>by split_ifs <;> first | exact hw Q | exact le_rfl) hr
    simpa only [hrQ,if_true] using h
  calc
    _≤∑ Q∈F,∑ v∈R,if v∈Q.val then w Q else 0 := Finset.sum_le_sum hCharge
    _≤∑ Q : ConnectedPolymer G,∑ v∈R,if v∈Q.val then w Q else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun Q _ _=>
        Finset.sum_nonneg fun v _=>by split_ifs <;> first | exact hw Q | exact le_rfl)
    _=∑ v∈R,∑ Q∈rootedPolymers G v,w Q := by
      rw [Finset.sum_comm]
      simp [rootedPolymers,Finset.sum_filter]
    _≤∑ _v∈R,q/(1-(D:ℝ)^2*q) := Finset.sum_le_sum fun v _=>rooted_weight_sum_le G D hD v q hq hSmall
    _=(R.card:ℝ)*(q/(1-(D:ℝ)^2*q)) := by simp

open Classical in
/-- Uniform incompatibility sum. The extra factor (D+1)|P| charges
every incompatible polymer to one root in the closed neighbor set of
P, without sacrificing the geometric rooted estimate. -/
theorem incompatible_weight_sum_le [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ r,G.degree r≤D) (P : ConnectedPolymer G) (q : ℝ)
    (hq : 0≤q) (hSmall : (D:ℝ)^2*q<1) :
    (∑ Q∈Finset.univ.filter (fun Q=>Q=P ∨ (incompatGraph G).Adj P Q),q^Q.val.card)≤
      ((D:ℝ)+1)*(P.val.card:ℝ)*q/(1-(D:ℝ)^2*q) := by
  classical
  let F := Finset.univ.filter (fun Q : ConnectedPolymer G=>Q=P ∨ (incompatGraph G).Adj P Q)
  let R := closedNeighborSet G P.val
  have hTouch (Q : ConnectedPolymer G) (hQ : Q∈F) :
      ∃ r∈R,r∈Q.val := incompatible_touches G P Q ((Finset.mem_filter.mp hQ).2)
  calc
    _ ≤ (R.card:ℝ)*(q/(1-(D:ℝ)^2*q)) :=
      weight_sum_le_of_touches G D hD F R hTouch q hq hSmall
    _≤_ := by
      have hR := card_closedNeighborSet G D hD P.val
      have hR' : (R.card:ℝ)≤((D:ℝ)+1)*(P.val.card:ℝ) := by exact_mod_cast hR
      exact (mul_le_mul_of_nonneg_right hR' (div_nonneg hq (sub_nonneg.mpr hSmall.le))).trans_eq
        (by ring)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
