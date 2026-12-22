module

public import TruthMines.ShortLinkReconstruction.VertexCutParity

/-!
# Spherical triangle links and rank propagation

A codimension-three link rules out the inconsistent alternating hexagon.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RankedReconstruction

open scoped BigOperators
open TruthMines.ShortLinkReconstruction

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem fin3_two_arcs : ∀ i j k : Fin 3,
    i ≠ j → k = i ∨ k = i+1 ∨ k = j ∨ k = j+1 := by decide

private theorem fin3_pair_order : ∀ i j : Fin 3,
    i ≠ j → j = i-1 ∨ i = j-1 := by decide

private theorem fin3_pred (i : Fin 3) : (i-1)+1=i ∧ i≠i-1 := (by decide : ∀ j : Fin 3, (j-1)+1=j ∧ j≠j-1) i

/-- In a spherical triangle complex, an alternating hexagon with one
persisting extra vertex on the changing-pair transitions carries a common
vertex of all three opposite pairs. -/
theorem alternating_hexagon_common_pair
    (F : Finset (Finset X)) (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (hD : (triangleDual F).Connected)
    (hEuler : (faces F 1).card + F.card = (faces F 2).card + 2)
    (A : Fin 3 → Finset X) (c : Fin 3 → X)
    (hA : ∀ i, (A i).card = 2)
    (hmeet : ∀ i, (A i ∩ A (i+1)).card = 1)
    (hl : ∀ i, insert (c i) (A i) ∈ F)
    (hr : ∀ i, insert (c i) (A (i+1)) ∈ F)
    (hchange : ∀ i, (triangleDual F).Adj ⟨insert (c i) (A i),hl i⟩
      ⟨insert (c i) (A (i+1)),hr i⟩)
    (hstay : ∀ i, (triangleDual F).Adj ⟨insert (c i) (A (i+1)),hr i⟩
      ⟨insert (c (i+1)) (A (i+1)),hl (i+1)⟩) :
    ∃ x, ∀ i, x ∈ A i := by
  classical
  by_contra hn
  have hex (i : Fin 3) : ∃ a : X, a ∈ A i ∧ a ∈ A (i+1) := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A i ∩ A (i+1)).card by rw [hmeet]; decide)
    exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  choose a ha hb using hex
  have hai : Function.Injective a := by
    intro i j h
    by_contra hij
    apply hn
    refine ⟨a i,?_⟩
    intro k
    rcases fin3_two_arcs i j k hij with hk | hk | hk | hk
    · rw [hk]; exact ha i
    · rw [hk]; exact hb i
    · rw [hk,h]; exact ha j
    · rw [hk,h]; exact hb j
  let C := Finset.univ.image a
  have hC : C.card = 3 := by
    change (Finset.univ.image a).card = 3
    rw [Finset.card_image_of_injective _ hai,Finset.card_univ]
    rfl
  have hprev (i : Fin 3) : a (i-1) ∈ A i := by
    simpa only [(fin3_pred i).1] using hb (i-1)
  have hrank (i : Fin 3) :
      A i = {a i,a (i-1)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha i
      · exact hprev i
    · rw [hA]
      simp [show a i ≠ a (i-1) from fun e => (fin3_pred i).2 (hai e)]
  have hsub (i : Fin 3) : A i ⊆ C := by
    rw [hrank]
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [C]
  have hunion (i : Fin 3) : A i ∪ A (i+1) = C := by
    have h := Finset.card_union_add_card_inter (A i) (A (i+1))
    rw [hA, hA, hmeet] at h
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hsub i) (hsub _))
    omega
  have hCedges x y (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : (primalGraph F).Adj x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg a h)
    have hfac (i : Fin 3) : ∀ z ∈ A i, z ∈ insert (c i) (A i) :=
      fun _ hz => Finset.mem_insert_of_mem hz
    refine ⟨hxy,?_⟩
    rcases fin3_pair_order i j hij with rfl | rfl
    · exact ⟨_,Finset.mem_filter.mpr ⟨hl i,hfac i _ (ha i),hfac i _ (hprev i)⟩⟩
    · exact ⟨_,Finset.mem_filter.mpr ⟨hl j,hfac j _ (hprev j),hfac j _ (ha j)⟩⟩
  have hcO (i : Fin 3) : c i ∉ C := by
    have hnot (Q : Finset X) (hQ : Q.card = 2) (hF : insert (c i) Q ∈ F) : c i ∉ Q := by
      intro e
      have h := htri _ hF
      rw [Finset.insert_eq_of_mem e,hQ] at h
      omega
    rw [← hunion i]
    intro hx
    exact (Finset.mem_union.mp hx).elim (hnot _ (hA i) (hl i)) (hnot _ (hA (i+1)) (hr i))
  obtain ⟨P,hle,hP,hPcard⟩ := exists_primal_tree_on_used F htri hD
  have hTree := dualOutside_isTree_of_euler F htri htwo P hle hP hD
    (show Nat.card P.edgeSet + F.card = (faces F 2).card + 1 by omega)
  obtain ⟨p,hp⟩ := triangle_cut_potential_of_dualTree F htri htwo P hP hTree C hC hCedges
  let L (i : Fin 3) : ↑F := ⟨insert (c i) (A i),hl i⟩
  let R (i : Fin 3) : ↑F := ⟨insert (c i) (A (i+1)),hr i⟩
  have eqL (i : Fin 3) : p (L i) + p (R i) = 0 := by
    have hnot : ¬ (L i).val ∩ (R i).val ⊆ C :=
      fun e => hcO i (e (Finset.mem_inter.mpr ⟨by simp [L],by simp [R]⟩))
    simpa [hnot] using hp (L i) (R i) (hchange i)
  have eqR (i : Fin 3) : p (R i) + p (L (i+1)) = 1 := by
    have hEq : (R i).val ∩ (L (i+1)).val = A (i+1) := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,Finset.mem_insert_of_mem hx⟩
      · rw [(hstay i).2,hA]
    have hsub' : (R i).val ∩ (L (i+1)).val ⊆ C := by rw [hEq]; exact hsub _
    simpa [hsub'] using hp (R i) (L (i+1)) (hstay i)
  have hsumL : (∑ i : Fin 3, (p (L i)+p (R i))) = 0 := by simp [eqL]
  have hsumR : (∑ i : Fin 3, (p (R i)+p (L (i+1)))) = 1 := by
    calc
      _ = ∑ _ : Fin 3, (1 : ZMod 2) := Finset.sum_congr rfl (fun i _ => eqR i)
      _ = 1 := by decide
  let shift : Fin 3 ≃ Fin 3 :=
    { toFun := fun i => i+1
      invFun := fun i => i-1
      left_inv := by decide
      right_inv := by decide }
  have hShift : (∑ i : Fin 3, p (L (i+1))) = ∑ i : Fin 3, p (L i) :=
    Equiv.sum_comp shift (fun i => p (L i))
  rw [Finset.sum_add_distrib,hShift,add_comm] at hsumR
  rw [Finset.sum_add_distrib] at hsumL
  have : (0 : ZMod 2) = 1 := hsumL.symm.trans hsumR
  exact zero_ne_one this


/-- The finite triangle-link conditions extracted from a codimension-three
face of a closed combinatorial manifold. -/
structure TriangleSphereData (F : Finset (Finset X)) : Prop where
  triangle_card : ∀ t ∈ F, t.card = 3
  edge_two : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
    (trianglesAtPair F x y).card = 2
  dual_connected : (triangleDual F).Connected
  euler : (faces F 1).card + F.card = (faces F 2).card + 2

variable {V : Type*} [Fintype V] {n : ℕ}

def chartFacet (chart : V → Fin n ↪ X) (t : V) : Finset X :=
  Finset.univ.image (chart t)

noncomputable def triangleLinkList (chart : V → Fin n ↪ X) (C : Finset X) :
    Finset (Finset X) := by
  classical
  exact ((Finset.univ.image (chartFacet chart)).filter (fun f => C ⊆ f)).image (fun f => f \ C)

private theorem image_compl_ranks (chart : V → Fin n ↪ X) (t : V)
    (l m h : Fin n) (S : Finset (Fin n))
    (hS : ∀ j, j ∈ S ↔ j ≠ l ∧ j ≠ m ∧ j ≠ h) (C : Finset X)
    (hc : S.image (chart t) = C) :
    chartFacet chart t \ C = insert (chart t m) {chart t l, chart t h} := by
  classical
  have hin (j : Fin n) : chart t j ∈ chartFacet chart t := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hout (j : Fin n) (hJ : j=l ∨ j=m ∨ j=h) : chart t j ∉ C := by
    intro hh
    rw [← hc] at hh
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hh
    obtain rfl := (chart t).injective eq
    obtain ⟨h1,h2,h3⟩ := (hS _).mp hi
    exact hJ.elim h1 (fun e => e.elim h2 h3)
  ext x
  constructor
  · intro hx
    obtain ⟨ht,hout⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    have hnot : j ∉ S := fun h => hout (hc ▸ Finset.mem_image.mpr ⟨j,h,rfl⟩)
    have hO : j = l ∨ j = m ∨ j = h := by
      by_contra hh
      apply hnot
      apply (hS _).mpr
      tauto
    rcases hO with rfl | rfl | rfl <;> simp
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hin _,hout m (Or.inr (Or.inl rfl))⟩
    · exact Finset.mem_sdiff.mpr ⟨hin _,hout l (Or.inl rfl)⟩
    · exact Finset.mem_sdiff.mpr ⟨hin _,hout h (Or.inr (Or.inr rfl))⟩

/-- The rank next to an already-synchronized rank cannot exchange its
two remaining neighboring ranks across any of the alternating hexagon's
ridges. The fixed complementary chart ranks carry the cycle in a sphere
link. -/
theorem synchronize_rank_in_hexagon
    (chart : V → Fin n ↪ X) (l m h : Fin n)
    (hlm : l ≠ m) (hlh : l ≠ h) (hmh : m ≠ h)
    (L R : Fin 3 → V)
    (lowFixed : ∀ i j, j ≠ l → chart (L i) j = chart (R i) j)
    (farFixed : ∀ i j, j ≠ l → j ≠ m → j ≠ h →
      chart (R i) j = chart (L (i+1)) j)
    (lowLost : ∀ i, chart (L i) l ∉ chartFacet chart (R i))
    (midRidge : ∀ i,
      chartFacet chart (R i) ∩ chartFacet chart (L (i+1)) =
        (chartFacet chart (R i)).erase (chart (R i) m) ∧
      chartFacet chart (R i) ∩ chartFacet chart (L (i+1)) =
        (chartFacet chart (L (i+1))).erase (chart (L (i+1)) m))
    (hSphere : ∀ C, C ⊆ chartFacet chart (L 0) →
      (chartFacet chart (L 0) \ C).card = 3 → TriangleSphereData (triangleLinkList chart C)) :
    ∀ i, chart (R i) h = chart (L (i+1)) h ∧
      chart (R i) l = chart (L (i+1)) l := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j => j ≠ l ∧ j ≠ m ∧ j ≠ h
  have hS (j : Fin n) : j ∈ S ↔ j ≠ l ∧ j ≠ m ∧ j ≠ h := by simp [S]
  let C := S.image (chart (L 0))
  have hLo (i : Fin 3) : S.image (chart (L i)) = S.image (chart (R i)) := by
    apply Finset.image_congr
    intro j hj
    exact lowFixed i j ((hS j).mp hj).1
  have hMi (i : Fin 3) : S.image (chart (R i)) = S.image (chart (L (i+1))) := by
    apply Finset.image_congr
    intro j hj
    exact farFixed i j ((hS j).mp hj).1 ((hS j).mp hj).2.1 ((hS j).mp hj).2.2
  have hcL (i : Fin 3) : S.image (chart (L i)) = C := by
    fin_cases i
    · rfl
    · exact ((hLo 0).trans (hMi 0)).symm
    · exact ((hLo 1).trans (hMi 1)).symm.trans ((hLo 0).trans (hMi 0)).symm
  have hcR (i : Fin 3) : S.image (chart (R i)) = C := (hLo i).symm.trans (hcL i)
  let F := triangleLinkList chart C
  let A (i : Fin 3) : Finset X := {chart (L i) l,chart (L i) h}
  let b (i : Fin 3) : X := chart (L i) m
  have hA (i : Fin 3) : (A i).card = 2 := by
    simp [A,show chart (L i) l ≠ chart (L i) h from fun e => hlh ((chart (L i)).injective e)]
  have hLocL (i : Fin 3) : chartFacet chart (L i) \ C = insert (b i) (A i) :=
    image_compl_ranks chart (L i) l m h S hS C (hcL i)
  have hLocR0 (i : Fin 3) : chartFacet chart (R i) \ C =
      {chart (R i) m,chart (R i) l,chart (R i) h} :=
    image_compl_ranks chart (R i) l m h S hS C (hcR i)
  have hPair (i : Fin 3) : ({chart (R i) l,chart (R i) h} : Finset X) = A (i+1) := by
    have he := congrArg (fun f : Finset X => f \ C) ((midRidge i).1.symm.trans (midRidge i).2)
    have hs (t : V) : ((chartFacet chart t).erase (chart t m)) \ C =
        (chartFacet chart t \ C).erase (chart t m) := by
      ext x
      simp only [Finset.mem_erase,Finset.mem_sdiff]
      tauto
    rw [hs,hs,hLocR0,hLocL] at he
    have hneR : chart (R i) m ∉ ({chart (R i) l,chart (R i) h} : Finset X) := by
      simp [show chart (R i) m ≠ chart (R i) l from fun e => hlm.symm ((chart (R i)).injective e),
        show chart (R i) m ≠ chart (R i) h from fun e => hmh ((chart (R i)).injective e)]
    have hneL : b (i+1) ∉ A (i+1) := by
      simp [b,A,show chart (L (i+1)) m ≠ chart (L (i+1)) l from fun e => hlm.symm ((chart (L (i+1))).injective e),
        show chart (L (i+1)) m ≠ chart (L (i+1)) h from fun e => hmh ((chart (L (i+1))).injective e)]
    simpa [Finset.erase_insert hneR, Finset.erase_insert hneL,b] using he
  have hLocR (i : Fin 3) : chartFacet chart (R i) \ C = insert (b i) (A (i+1)) := by
    rw [hLocR0,← lowFixed i m hlm.symm,← hPair]
  have hsubC (u : V) (hu : S.image (chart u)=C) : C ⊆ chartFacet chart u := by
    rw [← hu]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hResidL (i : Fin 3) : insert (b i) (A i) ∈ F := by
    rw [← hLocL]
    unfold F triangleLinkList
    exact Finset.mem_image.mpr ⟨chartFacet chart (L i),Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨L i,Finset.mem_univ _,rfl⟩,hsubC _ (hcL i)⟩,rfl⟩
  have hResidR (i : Fin 3) : insert (b i) (A (i+1)) ∈ F := by
    rw [← hLocR]
    unfold F triangleLinkList
    exact Finset.mem_image.mpr ⟨chartFacet chart (R i),Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨R i,Finset.mem_univ _,rfl⟩,hsubC _ (hcR i)⟩,rfl⟩
  have hbne (i : Fin 3) : b i ∉ A i := by
    simp [b,A,show chart (L i) m ≠ chart (L i) l from fun e => hlm.symm ((chart (L i)).injective e),
        show chart (L i) m ≠ chart (L i) h from fun e => hmh ((chart (L i)).injective e)]
  have hSphereF : TriangleSphereData F := hSphere C (hsubC _ (hcL 0)) (by
    rw [hLocL,Finset.card_insert_of_notMem (hbne 0),hA])
  have hmeet' (i : Fin 3) : A i ∩ A (i+1) = {chart (L i) h} := by
    ext x
    have hhigh := lowFixed i h hlh.symm
    have hLow : chart (L i) l ∉ A (i+1) := by
      rw [← hPair]
      intro e
      apply lowLost i
      simp only [Finset.mem_insert,Finset.mem_singleton] at e
      rcases e with e | e
      · rw [e]; exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
      · rw [e]; exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
    constructor
    · intro hm
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hm
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (hLow hb).elim
      · simp
    · intro he
      obtain rfl := Finset.mem_singleton.mp he
      refine Finset.mem_inter.mpr ⟨by simp [A],?_⟩
      rw [← hPair,hhigh]
      simp
  have hmeet (i : Fin 3) : (A i ∩ A (i+1)).card = 1 := by simp [hmeet']
  have hChange (i : Fin 3) : (triangleDual F).Adj
      ⟨insert (b i) (A i),hResidL i⟩ ⟨insert (b i) (A (i+1)),hResidR i⟩ := by
    have hEq : insert (b i) (A i) ∩ insert (b i) (A (i+1)) = insert (b i) {chart (L i) h} := by
      rw [← hmeet']
      ext x
      simp only [Finset.mem_insert,Finset.mem_inter]
      tauto
    have hCard : (insert (b i) (A i) ∩ insert (b i) (A (i+1))).card = 2 := by
      rw [hEq]
      simp [b,show chart (L i) m ≠ chart (L i) h from fun e => hmh ((chart (L i)).injective e)]
    refine ⟨?_,hCard⟩
    intro e
    have he : insert (b i) (A i) = insert (b i) (A (i+1)) := congrArg Subtype.val e
    rw [← he,Finset.inter_self,hSphereF.triangle_card _ (hResidL i)] at hCard
    omega
  have hStay (i : Fin 3) : (triangleDual F).Adj
      ⟨insert (b i) (A (i+1)),hResidR i⟩ ⟨insert (b (i+1)) (A (i+1)),hResidL (i+1)⟩ := by
    have hm (i : Fin 3) : b i = chart (R i) m := lowFixed _ _ hlm.symm
    have hneB : b i ∉ A (i+1) := by
      rw [hm,← hPair]
      simp [show chart (R i) m ≠ chart (R i) l from fun e => hlm.symm ((chart (R i)).injective e),
        show chart (R i) m ≠ chart (R i) h from fun e => hmh ((chart (R i)).injective e)]
    have hBC : b i ≠ b (i+1) := by
      intro e
      have h1 : b i ∈ chartFacet chart (R i) :=
        (Finset.mem_sdiff.mp (show b i ∈ chartFacet chart (R i) \ C by rw [hLocR]; simp)).1
      have h2 : b (i+1) ∈ chartFacet chart (L (i+1)) :=
        (Finset.mem_sdiff.mp (show b (i+1) ∈ chartFacet chart (L (i+1)) \ C by rw [hLocL]; simp)).1
      have hIn : b i ∈ chartFacet chart (R i) ∩ chartFacet chart (L (i+1)) :=
        Finset.mem_inter.mpr ⟨h1,e.symm ▸ h2⟩
      rw [(midRidge i).1,hm] at hIn
      exact (Finset.mem_erase.mp hIn).1 rfl
    have hEq : insert (b i) (A (i+1)) ∩ insert (b (i+1)) (A (i+1)) = A (i+1) := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_inter]
      constructor
      · rintro ⟨h1,h2⟩
        rcases h1 with rfl | ha
        · exact h2.resolve_left hBC
        · exact ha
      · intro hx
        exact ⟨Or.inr hx,Or.inr hx⟩
    refine ⟨?_,by rw [hEq,hA]⟩
    intro e
    have e' := congrArg Subtype.val e
    have hx : b i ∈ insert (b i) (A (i+1)) := by simp
    rw [show insert (b i) (A (i+1)) = insert (b (i+1)) (A (i+1)) from e'] at hx
    exact hneB ((Finset.mem_insert.mp hx).resolve_left hBC)
  obtain ⟨x,hx⟩ := alternating_hexagon_common_pair F hSphereF.triangle_card hSphereF.edge_two
    hSphereF.dual_connected hSphereF.euler A b hA hmeet hResidL hResidR hChange hStay
  have eqHigh (i : Fin 3) : x = chart (L i) h := by
    have hn : x ≠ chart (L i) l := by
      intro e
      apply lowLost i
      have hh := hx (i+1)
      rw [← hPair] at hh
      rw [← e]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with e' | e'
      · rw [e']; exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
      · rw [e']; exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
    have hh := hx i
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_left hn
  intro i
  have hh : chart (R i) h = chart (L (i+1)) h :=
    (lowFixed i h hlh.symm).symm.trans ((eqHigh i).symm.trans (eqHigh (i+1)))
  refine ⟨hh,?_⟩
  have he : chart (R i) l ∈ A (i+1) := by rw [←hPair]; simp
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at he
  exact he.resolve_right (fun e => hlh ((chart (R i)).injective (e.trans hh.symm)))

#print axioms synchronize_rank_in_hexagon


variable {n : ℕ}

/-- In a ranked chart, the common ridge of a move omits its namesake corner. -/
def ExactRidges (chart : V → Fin n ↪ X) (move : Fin n → V → V) : Prop :=
  ∀ i t, chartFacet chart t ∩ chartFacet chart (move i t) =
    (chartFacet chart t).erase (chart t i)

theorem chart_mem (chart : V → Fin n ↪ X) (t : V) (i : Fin n) :
    chart t i ∈ chartFacet chart t :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem rank_omitted (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (i : Fin n) (t : V) :
    chart t i ∉ chartFacet chart (move i t) := by
  intro e
  have hn := Finset.mem_inter.mpr ⟨chart_mem chart t i,e⟩
  rw [hR i t] at hn
  exact (Finset.mem_erase.mp hn).1 rfl

theorem rank_stays_in_ridge (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (i j : Fin n) (t : V) (hne : j ≠ i) :
    chart t j ∈ chartFacet chart (move i t) := by
  have hm : chart t j ∈ chartFacet chart t ∩ chartFacet chart (move i t) := by
    rw [hR i t]
    exact Finset.mem_erase.mpr
      ⟨fun e => hne ((chart t).injective e),chart_mem chart t j⟩
  exact (Finset.mem_inter.mp hm).2

private theorem last_corner (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (hI : ∀ i, Function.Involutive (move i))
    (i j : Fin n) (t : V) (hne : j ≠ i)
    (hfix : ∀ k, k ≠ i → k ≠ j → chart t k = chart (move i t) k) :
    chart t j = chart (move i t) j := by
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (rank_stays_in_ridge chart move hR i j t hne)
  have hki : k ≠ i := by
    intro e
    rw [e] at hk
    have hh := rank_omitted chart move hR i (move i t)
    rw [hI i t,hk] at hh
    exact hh (chart_mem chart t j)
  by_cases hkj : k = j
  · exact (hkj ▸ hk).symm
  · exact False.elim (hkj ((chart t).injective ((hfix k hki hkj).trans hk)))

/-- The hexagonal rank residues needed for propagation. -/
def ConsecutiveHexagons (move : Fin n → V → V) : Prop :=
  ∀ l r : Fin n, l.val + 1 = r.val → r.val + 1 < n →
    ∀ t, ∃ L R : Fin 3 → V, R 0 = t ∧
      (∀ i, move l (L i) = R i) ∧ (∀ i, move r (R i) = L (i+1))

/-- Once far corners are transported by squares, spherical triangle links
synchronize every adjacent-rank corner as well. -/
theorem synchronize_ranked_ridges
    (chart : V → Fin n ↪ X) (move : Fin n → V → V)
    (hR : ExactRidges chart move) (hI : ∀ i, Function.Involutive (move i))
    (hsphere : ∀ t C, C ⊆ chartFacet chart t → (chartFacet chart t \ C).card = 3 →
      TriangleSphereData (triangleLinkList chart C))
    (hfar : ∀ i j : Fin n, i.val+1 < j.val ∨ j.val+1 < i.val →
      ∀ t, chart t j = chart (move i t) j)
    (hhex : ConsecutiveHexagons move) :
    ∀ i j : Fin n, j ≠ i → ∀ t, chart t j = chart (move i t) j := by
  intro i
  have aux : ∀ k : ℕ, ∀ r : Fin n, r.val = k →
      ∀ j : Fin n, j ≠ r → ∀ t, chart t j = chart (move r t) j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r hr j hj t
      by_cases hGap : r.val+1 < j.val ∨ j.val+1 < r.val
      · exact hfar r j hGap t
      have hJ : j.val ≠ r.val := fun e => hj (Fin.ext e)
      by_cases hedge : r.val = 0 ∨ ¬ r.val+1 < n
      · apply last_corner chart move hR hI r j t hj
        intro s hsr hsj
        have hS : s.val ≠ r.val := fun e => hsr (Fin.ext e)
        have hSJ : s.val ≠ j.val := fun e => hsj (Fin.ext e)
        apply hfar
        rcases hedge with h0|hmax <;> omega
      · push Not at hedge
        let l : Fin n := ⟨r.val-1,by omega⟩
        let h : Fin n := ⟨r.val+1,hedge.2⟩
        have hl : l.val+1 = r.val := by change r.val-1+1=r.val; omega
        have hh : h.val = r.val+1 := rfl
        have hlr : l ≠ r := fun e => by have := congrArg Fin.val e; omega
        have hlh : l ≠ h := fun e => by have := congrArg Fin.val e; omega
        have hrh : r ≠ h := fun e => by have := congrArg Fin.val e; omega
        have hLower : l.val < k := by omega
        obtain ⟨L,R,ht,hlow,hmid⟩ := hhex l r hl hedge.2 t
        have hlowFixed (i : Fin 3) (s : Fin n) (hne : s ≠ l) :
            chart (L i) s = chart (R i) s := by
          rw [← hlow]
          exact ih l.val hLower l rfl s hne (L i)
        have hfarFixed (i : Fin 3) (s : Fin n) (hsl : s ≠ l) (hsr : s ≠ r) (hsh : s ≠ h) :
            chart (R i) s = chart (L (i+1)) s := by
          rw [← hmid]
          have hSL : s.val ≠ l.val := fun e => hsl (Fin.ext e)
          have hSR : s.val ≠ r.val := fun e => hsr (Fin.ext e)
          have hSH : s.val ≠ h.val := fun e => hsh (Fin.ext e)
          exact hfar r s (by omega) _
        have hlowLost (i : Fin 3) : chart (L i) l ∉ chartFacet chart (R i) := by
          rw [← hlow]
          exact rank_omitted chart move hR l (L i)
        have hmidRidge (i : Fin 3) :
            chartFacet chart (R i) ∩ chartFacet chart (L (i+1)) =
              (chartFacet chart (R i)).erase (chart (R i) r) ∧
            chartFacet chart (R i) ∩ chartFacet chart (L (i+1)) =
              (chartFacet chart (L (i+1))).erase (chart (L (i+1)) r) := by
          have he : move r (L (i+1))=R i := by rw [← hmid,hI]
          constructor
          · rw [← hmid]; exact hR r (R i)
          · rw [Finset.inter_comm,← he]; exact hR r (L (i+1))
        have hc := synchronize_rank_in_hexagon chart l r h hlr hlh hrh L R
          hlowFixed hfarFixed hlowLost hmidRidge (hsphere (L 0)) 0
        have he : L (0+1) = move r t := by rw [← hmid,ht]
        have hu : j=l ∨ j=h := by
          by_cases h' : j.val < r.val
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        rcases hu with hjl|hjh
        · rw [hjl]; simpa only [ht,he] using hc.2
        · rw [hjh]; simpa only [ht,he] using hc.1
  exact aux i.val i rfl

#print axioms synchronize_ranked_ridges

end TruthMines.RankedReconstruction
