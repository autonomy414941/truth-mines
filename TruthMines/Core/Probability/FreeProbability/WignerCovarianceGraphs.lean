/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WignerExpectedMoments

/-! # Two-trace covariance and the connected walk bound

Only a shared unordered entry can correlate two walks. A singleton
edge kills the joint expectation and one marginal expectation. A
connected pair of length k walks using every edge twice has at most k
vertices: the putative tree with k+1 vertices would force at least four
traversals of the shared bridge. This is the actual combinatorial
inverse-square variance estimate, not an assumption of independence
across matrix sizes.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace TruthMines.Core.Probability.Wigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {α κ : Type*} [Fintype α] [Fintype κ] {N : ℕ}

def stepAddress (γ : Perm α) (x : α→Fin N) (i : α) : ℕ :=
  entryIndex (x i).val (x (γ i)).val

theorem stepAddress_eq_iff (γ : Perm α) (δ : Perm κ) (x : α→Fin N) (y : κ→Fin N)
    (i : α) (j : κ) :
    stepAddress γ x i=stepAddress δ y j ↔
      (x i=y j ∧ x (γ i)=y (δ j)) ∨ (x i=y (δ j) ∧ x (γ i)=y j) := by
  simp only [stepAddress,entryIndex_eq_iff,Fin.ext_iff]

def addresses (γ : Perm α) (x : α→Fin N) : Finset ℕ :=
  univ.image (stepAddress γ x)

theorem stepAddress_mem (γ : Perm α) (x : α→Fin N) (i : α) :
    stepAddress γ x i∈addresses γ x := by simp [addresses]

def walkFromAddresses (γ : Perm α) (x : α→Fin N) (z : addresses γ x→ℂ) : ℂ :=
  ∏ i, orientedValue (x i).val (x (γ i)).val (z ⟨stepAddress γ x i,stepAddress_mem γ x i⟩)

theorem measurable_walkFromAddresses (γ : Perm α) (x : α→Fin N) :
    Measurable (walkFromAddresses γ x) := by
  unfold walkFromAddresses
  exact Finset.measurable_fun_prod _ (fun i _=>
    (measurable_orientedValue _ _).comp (measurable_pi_apply _))

def walkCovariance (X : ℕ→Ω→ℂ) (γ : Perm α) (x y : α→Fin N) : ℂ :=
  (∫ ω,walkProduct X γ x ω*walkProduct X γ y ω ∂μ) -
    (∫ ω,walkProduct X γ x ω ∂μ)*(∫ ω,walkProduct X γ y ω ∂μ)

theorem walkCovariance_zero_of_disjoint (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (γ : Perm α) (x y : α→Fin N)
    (h : Disjoint (addresses γ x) (addresses γ y)) : walkCovariance (μ:=μ) X γ x y=0 := by
  have hi := (hI.indepFun_finset _ _ h hM).comp (measurable_walkFromAddresses γ x)
    (measurable_walkFromAddresses γ y)
  exact sub_eq_zero.mpr (hi.integral_fun_mul_eq_mul_integral
    (measurable_walkProduct X hM γ x).aestronglyMeasurable
    (measurable_walkProduct X hM γ y).aestronglyMeasurable)

theorem walkProduct_sum (X : ℕ→Ω→ℂ) (γ : Perm α) (δ : Perm κ) (x : α⊕κ→Fin N)
    (ω : Ω) :
    walkProduct X (Equiv.sumCongr γ δ) x ω =
      walkProduct X γ (x∘Sum.inl) ω*walkProduct X δ (x∘Sum.inr) ω := by
  unfold walkProduct
  rw [Fintype.prod_sum_type]
  rfl

theorem edgeMultiplicity_embedding_le {γ : Perm α} {δ : Perm κ}
    (φ : κ→α) (hφ : Function.Injective φ) (hγ : ∀ j,γ (φ j)=φ (δ j))
    (x : α→Fin N) (i : κ) :
    edgeMultiplicity δ (x∘φ) (walkEdge δ (x∘φ) i) ≤
      edgeMultiplicity γ x (walkEdge γ x (φ i)) := by
  classical
  let f : edgeFiber δ (x∘φ) (walkEdge δ (x∘φ) i) →
      edgeFiber γ x (walkEdge γ x (φ i)) := fun j =>
    ⟨φ j.val,by
      have h := (mem_edgeFiber δ (x∘φ) _ _).mp j.prop
      rw [walkEdge_eq_iff] at h
      rw [mem_edgeFiber,walkEdge_eq_iff,hγ,hγ]
      exact h⟩
  have hf : Function.Injective f := fun a b hh => Subtype.ext
    (hφ (congrArg (fun j : edgeFiber γ x (walkEdge γ x (φ i))=>j.val) hh))
  simpa [edgeMultiplicity,Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem walkCovariance_zero_of_singleton (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (γ : Perm α) (z : α⊕α→Fin N)
    (e : Sym2 (WalkVertex z)) (he : e∈walkEdges (Equiv.sumCongr γ γ) z)
    (hs : edgeMultiplicity (Equiv.sumCongr γ γ) z e=1) :
    walkCovariance (μ:=μ) X γ (z∘Sum.inl) (z∘Sum.inr)=0 := by
  let δ := Equiv.sumCongr γ γ
  have hz := integral_walkProduct_zero_of_single X hI hM hZ δ z e he hs
  simp_rw [δ,walkProduct_sum] at hz
  rw [walkCovariance,hz,zero_sub,neg_eq_zero]
  obtain ⟨i,rfl⟩ := (mem_walkEdges_iff δ z e).mp he
  cases i with
  | inl i =>
    have hle := edgeMultiplicity_embedding_le (γ:=δ) (δ:=γ) Sum.inl Sum.inl_injective
      (fun _=>rfl) z i
    have hp := edgeMultiplicity_pos γ (z∘Sum.inl) _ (walkEdges_mem γ (z∘Sum.inl) i)
    rw [hs] at hle
    rw [integral_walkProduct_zero_of_single X hI hM hZ γ (z∘Sum.inl) _
      (walkEdges_mem γ _ i) (by omega),zero_mul]
  | inr i =>
    have hle := edgeMultiplicity_embedding_le (γ:=δ) (δ:=γ) Sum.inr Sum.inr_injective
      (fun _=>rfl) z i
    have hp := edgeMultiplicity_pos γ (z∘Sum.inr) _ (walkEdges_mem γ (z∘Sum.inr) i)
    rw [hs] at hle
    rw [integral_walkProduct_zero_of_single X hI hM hZ γ (z∘Sum.inr) _
      (walkEdges_mem γ _ i) (by omega),mul_zero]

private theorem sameCycle_inl (γ : Perm α) (i j : α) (h : γ.SameCycle i j) :
    (Equiv.sumCongr γ γ).SameCycle (Sum.inl i) (Sum.inl j) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  exact ⟨(n:ℤ),by
    rw [zpow_natCast]
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]; rfl⟩

private theorem sameCycle_inr (γ : Perm α) (i j : α) (h : γ.SameCycle i j) :
    (Equiv.sumCongr γ γ).SameCycle (Sum.inr i) (Sum.inr j) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  exact ⟨(n:ℤ),by
    rw [zpow_natCast]
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]; rfl⟩

/-- A common edge in a connected double trace, without singleton edges,
forces at most k distinct vertices for two cyclic words of length k. -/
theorem twoCycle_many_vertices_impossible (γ : Perm α) (z : α⊕α→Fin N)
    (hcyc : ∀ i j,γ.SameCycle i j)
    (i j : α) (hshare : walkEdge (Equiv.sumCongr γ γ) z (Sum.inl i)=
      walkEdge (Equiv.sumCongr γ γ) z (Sum.inr j))
    (h2 : ∀ e∈walkEdges (Equiv.sumCongr γ γ) z,2≤edgeMultiplicity (Equiv.sumCongr γ γ) z e) :
    Nat.card (WalkVertex z)≤Fintype.card α := by
  classical
  let δ := Equiv.sumCongr γ γ
  have hc (a : α) (ha : z (Sum.inl i)=z (Sum.inr a)) : (walkGraph δ z).Connected :=
    walkGraph_connected_of_two δ z (Sum.inl i) (Sum.inr a) ha (fun k=>by
      cases k with
      | inl b => exact Or.inl (sameCycle_inl γ i b (hcyc i b))
      | inr b => exact Or.inr (sameCycle_inr γ a b (hcyc a b)))
  have hconn : (walkGraph δ z).Connected := by
    rcases (walkEdge_eq_iff δ z (Sum.inl i) (Sum.inr j)).mp hshare with h|h
    · exact hc j h.1
    · exact hc (γ j) h.1
  have hv := walkVertex_card_le δ z hconn
  have hbound := twice_edges_le δ z h2
  simp only [Fintype.card_sum] at hbound
  by_contra! hn
  have heq : Nat.card (WalkVertex z)=(walkEdges δ z).card+1 := by omega
  have hmax : 2*(walkEdges δ z).card=Fintype.card (α⊕α) := by
    rw [Fintype.card_sum]
    omega
  obtain ⟨ht,htE⟩ := walkGraph_tree_of_max δ z hconn heq
  have htwo := multiplicity_eq_two_of_max δ z h2 hmax
  obtain ⟨i',hi₁,hi₂⟩ := walk_bridge_reverse δ z ht Sum.inl γ (fun _=>rfl) i (htE _)
  obtain ⟨j',hj₁,hj₂⟩ := walk_bridge_reverse δ z ht Sum.inr γ (fun _=>rfl) j (htE _)
  have hne (a : α⊕α) : z a≠z (δ a) := by
    intro hh
    have hh' : walkVertex z a=walkVertex z (δ a) := Subtype.ext hh
    have ha : (walkGraph δ z).Adj (walkVertex z a) (walkVertex z (δ a)) := htE a
    exact (walkGraph δ z).loopless.irrefl _ (hh' ▸ ha)
  have hii : i'≠i := fun hh=>hne (Sum.inl i) (hh ▸ hi₁)
  have hjj : j'≠j := fun hh=>hne (Sum.inr j) (hh ▸ hj₁)
  have hsub : ({Sum.inl i,Sum.inl i',Sum.inr j,Sum.inr j'}:Finset (α⊕α)) ⊆
      edgeFiber δ z (walkEdge δ z (Sum.inl i)) := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rw [mem_edgeFiber]
    rcases hp with rfl|rfl|rfl|rfl
    · rfl
    · exact (walkEdge_eq_iff δ z _ _).mpr (Or.inr ⟨hi₁,hi₂⟩)
    · exact hshare.symm
    · rw [hshare]
      exact (walkEdge_eq_iff δ z _ _).mpr (Or.inr ⟨hj₁,hj₂⟩)
  have hcard := card_le_card hsub
  have hcard' := htwo (walkEdge δ z (Sum.inl i)) (walkEdges_mem δ z _)
  unfold edgeMultiplicity at hcard'
  rw [hcard'] at hcard
  simp [hii,hii.symm,hjj,hjj.symm] at hcard

theorem walkCovariance_zero_of_many_vertices (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (γ : Perm α) (z : α⊕α→Fin N) (hcyc : ∀ i j,γ.SameCycle i j)
    (hlarge : Fintype.card α<Nat.card (WalkVertex z)) :
    walkCovariance (μ:=μ) X γ (z∘Sum.inl) (z∘Sum.inr)=0 := by
  classical
  by_cases hd : Disjoint (addresses γ (z∘Sum.inl)) (addresses γ (z∘Sum.inr))
  · exact walkCovariance_zero_of_disjoint X hI hM γ _ _ hd
  · rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨a,ha,hb⟩ := hd
    obtain ⟨i,_,hi⟩ := mem_image.mp (show a∈univ.image (stepAddress γ (z∘Sum.inl)) from ha)
    obtain ⟨j,_,hj⟩ := mem_image.mp (show a∈univ.image (stepAddress γ (z∘Sum.inr)) from hb)
    have hshare : walkEdge (Equiv.sumCongr γ γ) z (Sum.inl i)=
        walkEdge (Equiv.sumCongr γ γ) z (Sum.inr j) :=
      (walkEdge_eq_iff _ _ _ _).mpr ((stepAddress_eq_iff _ _ _ _ _ _).mp (hi.trans hj.symm))
    by_contra hn
    have h2 : ∀ e∈walkEdges (Equiv.sumCongr γ γ) z,
        2≤edgeMultiplicity (Equiv.sumCongr γ γ) z e := by
      intro e he
      by_contra! hs
      have hp := edgeMultiplicity_pos (Equiv.sumCongr γ γ) z e he
      exact hn (walkCovariance_zero_of_singleton X hI hM hZ γ z e he (by omega))
    exact (not_le_of_gt hlarge) (twoCycle_many_vertices_impossible γ z hcyc i j hshare h2)

end TruthMines.Core.Probability.Wigner
end
