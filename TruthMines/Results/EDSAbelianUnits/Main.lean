module

public import TruthMines.Results.EDSAbelianUnits.AtlasInstance
public import TruthMines.Results.EDSAbelianUnits.FactorLock
public import TruthMines.Results.EDSAbelianUnits.Debt
public import Mathlib.Tactic.Ring

/-! Assembly of the linear direct charge and the reset threshold. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSStrongLogLinear
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Charts
open TruthMines.Results.EDSStrongLogLinear.Coordinates
open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.TransportCount
open TruthMines.Results.EDSAbelianUnits.FactorLock
open scoped BigOperators

section

variable {P C I V A : Type*} (X : Model P C I V A)
variable [Fintype P] [DecidableEq C]

theorem fibre_card_cloud (c : C) : Nat.card (Fibre X c) = (cloud X c).card := by
  let e : Fibre X c ≃ ↥(cloud X c) := {
    toFun := fun p => ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property⟩⟩
    invFun := fun p => ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

end

section Direct

variable {Q A V G : Type*} [Fintype Q] [DecidableEq Q] [CommGroup G]
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
variable (M : Automaton Q A) {E : Setoid Q} (hE : Stable (R := E) M)
variable (π : differenceSpace E.r →ₗ[ℚ] V)
variable {Δ : transitionMonoid M →* Module.End ℚ V} (D : IrreducibleBlockData Δ)
variable (hπ : Instance.Compatible (Δ := Δ) M hE π)
variable (σ : G →* Equiv.Perm Q) (μ : G →* transitionMonoid M)
variable (hμ : ∀ g x, (μ g).val x = σ g x)
variable (hTrans : ∀ x y : Q, ∃ g, σ g x = y)

variable [Fintype (Quotient (codeEq E π))] [Fintype (Quotient (cloudEq E π D))]
variable [DecidableEq (Quotient (codeEq E π))] [DecidableEq (Quotient (cloudEq E π D))] [DecidableEq V]

omit [FiniteDimensional ℚ V] [DecidableEq Q] in
include hμ hTrans hπ in
theorem direct_img (honto : Function.Surjective π) (hs : M.IsStronglyConnected) (hr : M.IsSynchronizing)
    (c₀ : Quotient (cloudEq E π D)) :
    ∃ w : List A, w.length ≤ 2*(Fintype.card (Quotient (codeEq E π)) -
        Fintype.card (Quotient (cloudEq E π D)))-1 ∧
      (img (Instance.chartModel M hE π D hπ) c₀ w).card = 1 := by
  classical
  let : Fintype D.I := D.fin
  let : Nonempty D.I := nonempty_names D
  let X := Instance.chartModel M hE π D hπ
  let C := Quotient (cloudEq E π D)
  let nC := Fintype.card C
  let m := (cloud X c₀).card
  let q := Fintype.card (Quotient (codeEq E π)) - nC
  have hm (c : C) : (cloud X c).card = m := by
    rw [← fibre_card_cloud X c,show m=(cloud X c₀).card from rfl,← fibre_card_cloud X c₀]
    exact Nat.card_congr (AtlasInstance.transport M hE π D hπ σ μ hμ hTrans c c₀).point
  have hQ : q = nC*(m-1) := by
    change Fintype.card (Quotient (codeEq E π)) - Fintype.card C = _
    rw [← cloud_debt X]
    simp [hm,nC,C]
  have hmPos : 0 < m := Finset.card_pos.mpr (cloud_nonempty X c₀)
  have hnC : 0 < nC := Fintype.card_pos_iff.mpr ⟨c₀⟩
  by_cases hmOne : m = 1
  · exact ⟨([] : List A),Nat.zero_le _,by simpa only [img_nil] using hmOne⟩
  · have allActive (c : C) : ∃ j, active X c j := by
      have hcard : 1 < (cloud X c).card := by rw [hm]; omega
      obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
      have hxc := (Finset.mem_filter.mp hx).2
      have hyc := (Finset.mem_filter.mp hy).2
      have hdiff : ∃ j, X.read x j ≠ X.read y j := by
        by_contra! h
        exact hne (X.decode _ _ (hxc.trans hyc.symm) h)
      obtain ⟨j,hj⟩ := hdiff
      refine ⟨j,Finset.one_lt_card.mpr ⟨X.read x j,?_,X.read y j,?_,hj⟩⟩
      · exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      · exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
    have hReset := Instance.reset_model M hE π D hπ honto hs hr
    obtain ⟨_,u,_,hu⟩ := hReset (AtlasInstance.atlasBase M hE π D hπ c₀).val
    obtain ⟨c,a,j,hj,hDrop⟩ := Refined.first_drop X c₀ allActive ⟨u,hu⟩
    let b := X.cstep a c
    let T := AtlasInstance.atlas M hE π D hπ σ μ hμ hTrans b
    let : Fintype (Fibre X b) := Fintype.ofFinite _
    have hRead (x : Fibre X b) (i : D.I) : T.act.read x i = X.read x.val i :=
      AtlasInstance.atlas_read M hE π D hπ σ μ hμ hTrans b x i
    have hLive : LiveName T j := by
      obtain ⟨r,hr',s,hs',hne⟩ := Finset.one_lt_card.mp hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr'
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs'
      let x : Fibre X b := ⟨p,(Finset.mem_filter.mp hp).2⟩
      let y : Fibre X b := ⟨q,(Finset.mem_filter.mp hq).2⟩
      exact ⟨x,y,by rw [hRead,hRead]; exact hne⟩
    let : Nontrivial (Fibre X b) := by
      obtain ⟨x,y,hxy⟩ := hLive
      exact ⟨⟨x,y,fun h => hxy (congrArg (fun p => T.act.read p j) h)⟩⟩
    let P₀ : Plan X b := ⟨c,[a],fun p hp => by
      change X.part (X.step a p) = X.cstep a c
      rw [X.coherent,hp]⟩
    have hDropPlan : Drop X b P₀ j := by
      intro x y hx hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact hDrop p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    have hU := ChartInstance.unique_output M hE π D hπ
    have hC := ChartInstance.chart_connected M hE π D hπ
    obtain ⟨W,hW,hPoint⟩ := lock_all X b T hRead hU hC hReset P₀ hLive hDropPlan
    let K := Fintype.card (Refined.Node X)
    let S := ∑ o : Leaf T, volume T o
    let d := (∑ o : Leaf T, cutCost T o)-1
    have hK : K ≤ nC*S :=
      TransportCount.bound X T (fun c => AtlasInstance.transport M hE π D hπ σ μ hμ hTrans c b)
    have hW' : W.word.length ≤ 1 + d*K := hW
    have hM : Fintype.card (Fibre X b) = m := by
      rw [← Nat.card_eq_fintype_card,fibre_card_cloud,hm]
    have hNum : d*S+4 ≤ 2*m := by
      have h := numerical (P := Fibre X b) T
      change d*S+4 ≤ 2*Fintype.card (Fibre X b) at h
      rwa [hM] at h
    have hsmall : d*S+1 ≤ 2*(m-1)-1 := by omega
    obtain ⟨v,hv,hv'⟩ := steer_bounded (partAutomaton X)
      (strong_quotient M (Instance.stable_cloud M hE π D hπ) hs) c₀ W.src
    have hLen : (v++W.word).length ≤ 2*q-1 := by
      calc
        _ ≤ nC + d*K := by simp only [List.length_append]; change v.length ≤ nC-1 at hv; omega
        _ ≤ nC + d*(nC*S) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hK) _
        _ = nC*(d*S+1) := by ring
        _ ≤ nC*(2*(m-1)-1) := Nat.mul_le_mul_left _ hsmall
        _ = 2*q-nC := by rw [hQ,Nat.mul_sub,mul_one]; congr 1; ring
        _ ≤ _ := by omega
    have hContained : img X c₀ (v++W.word) ⊆ Image X b W := by
      intro p hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      rw [run_append]
      refine Finset.mem_image.mpr ⟨run X v z,?_ ,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [part_run,(Finset.mem_filter.mp hz).2,hv']
    have hAtMost : (img X c₀ (v++W.word)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun p hp q hq => hPoint p q (hContained hp) (hContained hq))
    have hAtLeast := Finset.card_pos.mpr (nonempty_img X c₀ (v++W.word))
    refine ⟨v++W.word,hLen,?_⟩
    change (img X c₀ (v++W.word)).card = 1
    omega

end Direct

universe u v

theorem direct_charge (A : Type v) : DirectCharge.{u,v} A := by
  classical
  intro Q V _ _ _ _ _ _ M E hE π Δ D _ _ hπ honto hU hr x
  have hs := hU.stronglyConnected
  obtain ⟨G,hComm,hMem,hTrans⟩ := hU
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hComm }
  let σ : G →* Equiv.Perm Q := G.subtype
  let μ := UnitAction.groupTransition M hMem
  have hμ : ∀ g p, (μ g).val p = σ g p := fun _ _ => rfl
  obtain ⟨w,hw,hImg⟩ := direct_img M hE π D hπ σ μ hμ hTrans honto hs hr
    (Quotient.mk (cloudEq E π D) x)
  refine ⟨w,hw,?_⟩
  intro y hxy
  let Z := img (Instance.chartModel M hE π D hπ) (Quotient.mk (cloudEq E π D) x) w
  have hx : Quotient.mk (codeEq E π) (M.eval x w) ∈ Z := by
    apply Finset.mem_image.mpr
    exact ⟨Quotient.mk (codeEq E π) x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
      Instance.run_model M hE π D hπ w x⟩
  have hy : Quotient.mk (codeEq E π) (M.eval y w) ∈ Z := by
    apply Finset.mem_image.mpr
    exact ⟨Quotient.mk (codeEq E π) y,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Quotient.sound hxy).symm⟩, Instance.run_model M hE π D hπ w y⟩
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hImg
  have he : Z = {p} := hp
  rw [he] at hx hy
  exact Quotient.exact ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)

theorem abelian_units_reset_bound_proof : AbelianUnitsEDSResetBound.{u,v} :=
  reset_bound_of_direct direct_charge

end TruthMines.Results.EDSAbelianUnits
