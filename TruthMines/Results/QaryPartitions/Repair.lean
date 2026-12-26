-- SPDX-License-Identifier: Apache-2.0
-- The reserve sizes and price comparison adapt the work of Guillaume
-- Baud and the Left to Solve contributors. See
-- TruthMines/Results/HypercubePartitions/Templates.lean and LICENSE-APACHE.
module

public import TruthMines.Results.QaryPartitions.Almost
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Exact additive templates

Replicate each position once per element of a large field of characteristic
two. Each active direction rescales the corresponding Vandermonde row by
a nonzero scalar, so the moments are freely attainable. The common binary
reserve for missing syndromes can use any single fixed nonzero direction.
-/

@[expose] public section

namespace TruthMines.Results.QaryPartitions

open TruthMines.Results.HypercubePartitions

open Finset Green40Record Green40Shared
open scoped Classical
noncomputable section

variable {B I H F : Type} [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]
  [Fintype I] [AddCommGroup H] [Fintype H] [Field F] {r a m n : ℕ}

def moments (r : ℕ) (u v : F) : Fin r → F := fun j => v * u ^ j.val

theorem interpolate (u : Fin r → F) (hu : Function.Injective u) (z : Fin r → F) :
    ∃ v : Fin r → F, ∑ i, moments r (u i) (v i) = z := by
  let A := Matrix.vandermonde u
  have det : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hu
  let v := Matrix.vecMul z A⁻¹
  have hv : Matrix.vecMul v A = z := by
    dsimp [v]
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr det),
      Matrix.vecMul_one]
  refine ⟨v,?_⟩
  funext j
  rw [Finset.sum_apply]
  exact congrFun hv j

private def replicate (w : I → B →+ H) (r : ℕ) (u : I → F) (e : B →+ F)
    (p : I × F) : B →+ H × (Fin r → F) :=
  AddMonoidHom.mk' (fun b => (w p.1 b, moments r (u p.1) (e b * p.2))) (by
    intro b c
    exact Prod.ext (map_add _ _ _) (funext fun j => by simp [moments, add_mul]))

omit [Module (ZMod 2) B] [Fintype B] [Fintype I] in
theorem mem_reachable {w : I → B →+ H} {y : H} :
    y ∈ reachable w r ↔ ∃ (p : Fin r ↪ I) (a : Fin r → B),
      (∀ i, a i ≠ 0) ∧ ∑ i, w (p i) (a i) = y := by
  simp only [reachable,mem_filter,mem_univ,true_and]

omit [Module (ZMod 2) B] [Fintype B] [Fintype I] in
private theorem replicate_hit [Fintype F] (w : I → B →+ H) (u : I ↪ F)
    (e : B →+ F) (he : Function.Injective e) {y : H} (hy : y ∈ reachable w r) (z : Fin r → F) :
    (y,z) ∈ reachable (replicate w r u e) r := by
  obtain ⟨p,b,nz,hp⟩ := mem_reachable.mp hy
  obtain ⟨v,hv⟩ := interpolate (u ∘ p) (u.injective.comp p.injective) z
  let k : Fin r ↪ I × F :=
    ⟨fun i => (p i, v i / e (b i)), fun _ _ h => p.injective (congrArg Prod.fst h)⟩
  refine mem_reachable.mpr ⟨ k,b,nz,Prod.ext ?_ ?_⟩
  · rw [Prod.fst_sum]
    exact hp
  · rw [Prod.snd_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hv
    change moments r (u (p i)) (e (b i)*(v i / e (b i))) = _
    rw [mul_div_cancel₀ _ (show e (b i) ≠ 0 by rw [← map_zero e]; exact he.ne (nz i))]
    rfl

variable [Nontrivial B]

omit [Fintype B] in
private theorem reserve_hit [Module (ZMod 2) H] {J : Type} [Fintype J] (g : J → H) :
    ∃ v : J → B →+ H, ∀ y ∈ Green40HoleShadow.shell g r, y ∈ reachable v r := by
  obtain ⟨b,hb⟩ := exists_ne (0:B)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hb
  let v := fun j => (f.smulRight (g j)).toAddMonoidHom
  refine ⟨v, fun y hy => ?_⟩
  obtain ⟨p,hp⟩ := (shell_pick ..).mp hy
  exact mem_reachable.mpr ⟨p,fun _ => b,fun _ => hb,by simpa [v,hf] using hp⟩

omit [Module (ZMod 2) B] [Nontrivial B] [Fintype B] [Fintype I] in
private theorem promote {J : Type} [Fintype J] {u : I → B →+ H} {v : J → B →+ H}
    (p : I ↪ J) (eq : ∀ i, v (p i) = u i) :
    reachable u r ⊆ reachable v r := by
  intro y hy
  obtain ⟨k,b,hb,hk⟩ := mem_reachable.mp hy
  exact mem_reachable.mpr ⟨k.trans p,b,hb,by simpa [eq] using hk⟩

omit [Nontrivial B] in
private theorem inclusion [Module (ZMod 2) F] [Fintype F] (h : Fintype.card B < Fintype.card F) :
    ∃ e : B →+ F, Function.Injective e := by
  have hd : Module.finrank (ZMod 2) B < Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=B),
      Module.card_eq_pow_finrank (K:=ZMod 2) (V:=F),ZMod.card] at h
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h
  obtain ⟨f,hf⟩ := Module.Free.exists_linearMap_injective_of_rank_lt
    (show Module.rank (ZMod 2) B < Module.rank (ZMod 2) F by
      rw [←Module.finrank_eq_rank,←Module.finrank_eq_rank]; exact_mod_cast hd)
  exact ⟨f.toAddMonoidHom,hf⟩

def Exact (w : I → B →+ H) (r : ℕ) := ∀ y, y ∈ reachable w r

variable [Module (ZMod 2) H] {w : I → B →+ H}

private theorem fill (hr : 1 ≤ r) (room : (reachable w r)ᶜ.card ≤ 2^(r*a)) :
    ∃ (J G : Type) (_ : Fintype J) (_ : AddCommGroup G) (_ : Fintype G)
      (v : J → B →+ G) (q : ℕ), Exact v r ∧
      Fintype.card J ≤ (Fintype.card I + r*2^a)*q ∧
      Fintype.card G = Fintype.card H*q^r := by
  let t := Fintype.card I+Fintype.card B+(r-1)*a+1
  have big : (r-1)*a ≤ t := by unfold t;omega
  have nz : t ≠ 0 := by unfold t;omega
  let K := GaloisField 2 t
  let _ : Fintype K := Fintype.ofFinite K
  have fc : Fintype.card K = 2^t := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 2 t nz
  have large : t < Fintype.card K := by rw [fc];exact Nat.lt_two_pow_self
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card K by unfold t at large; omega)
  obtain ⟨e,he⟩ := inclusion (show Fintype.card B < Fintype.card K by unfold t at large; omega)
  let T := (reachable w r)ᶜ
  have sz : Fintype.card (Fin r → K) = 2^(t-(r-1)*a+(r-1)*(t+a)) := by
    rw [Fintype.card_fun,Fintype.card_fin,fc,←pow_mul]
    congr 1
    rw [mul_add,←add_assoc,add_right_comm,Nat.sub_add_cancel big,mul_comm t r,add_comm,
      ←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hr]
  obtain ⟨g,full⟩ := RFTail.cover_tails T hr sz
  obtain ⟨v,hv⟩ := reserve_hit (B:=B) (r:=r) g
  let f := replicate w r u e
  refine ⟨(I × K) ⊕ RFTail.Bank T r (t+a) (t-(r-1)*a), H × (Fin r → K),inferInstance,
    inferInstance,inferInstance,Sum.elim f v,2^t,?_,?_,?_⟩
  · rintro ⟨y,z⟩
    by_cases h : y ∈ reachable w r
    · exact promote Function.Embedding.inl (fun _ => rfl) (replicate_hit w u e he h z)
    · exact promote Function.Embedding.inr (fun _ => rfl) (hv _ (full y (mem_compl.mpr h) z))
  · rw [Fintype.card_sum,Fintype.card_prod,fc,add_mul]
    exact Nat.add_le_add_left (RFTail.size_bank hr room big) _
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,fc]

private theorem repair (hr : 1 ≤ r) (hm : 1 ≤ m)
    (small : (4*m^2*r)^r*(reachable w r)ᶜ.card ≤ (Fintype.card I)^r) :
    ∃ (J G : Type) (_ : Fintype J) (_ : AddCommGroup G) (_ : Fintype G)
      (v : J → B →+ G), Exact v r ∧
      (m*Fintype.card J)^r*Fintype.card H ≤ ((m+1)*Fintype.card I)^r*Fintype.card G := by
  by_cases none : (reachable w r)ᶜ = ∅
  · refine ⟨I,H,inferInstance,inferInstance,inferInstance,w,?_,?_⟩
    · intro y
      by_contra no
      have h := mem_compl.mpr no
      rw [none] at h
      exact notMem_empty y h
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
  obtain ⟨a,room,budget⟩ :=
    dyadic_room hr (card_pos.mpr (nonempty_iff_ne_empty.mpr none)) small
  obtain ⟨J,G,jf,gg,gf,v,q,cv,cap,dim⟩ := fill hr room
  have le : m*(r*2^a) ≤ Fintype.card I :=
    (Nat.mul_le_mul_right _ (show m ≤ 2*m^2 by nlinarith)).trans budget
  have size : m*Fintype.card J ≤ (m+1)*Fintype.card I*q := by
    apply (Nat.mul_le_mul_left _ cap).trans
    rw [←mul_assoc,mul_add,add_mul m 1,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left le _)
  refine ⟨J,G,jf,gg,gf,v,cv,?_⟩
  rw [dim]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)).trans_eq
    (by rw [mul_pow _ q]; ring)

/-- Every fixed binary vector alphabet admits additive templates with
the counting cost arbitrarily close to one. -/
theorem templates (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Fintype B] [Nontrivial B]
    (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∃ (J G : Type) (_ : Fintype J) (_ : AddCommGroup G) (_ : Fintype G)
      (v : J → B →+ G), Exact v r ∧
      (m*(Fintype.card J*(Fintype.card B-1)))^r ≤ (m+5)^r*(r.factorial*Fintype.card G) := by
  let b := Fintype.card B-1
  let n := m+(4*m^2*r)^r*b^r
  have mn : m ≤ n := by unfold n;omega
  obtain ⟨I,A,H,L,M,P,u,miss,vol,price⟩ := almost B hr (hm.trans mn)
  have bp : 0 < b := Nat.sub_pos_of_lt Fintype.one_lt_card
  have room : (4*m^2*r)^r*(reachable u r)ᶜ.card ≤ (Fintype.card I)^r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^r by positivity)
    rw [←mul_pow,mul_right_comm]
    exact (Nat.mul_le_mul_right _ (show (4*m^2*r)^r*b^r ≤ n by unfold n;omega)).trans (miss.trans vol)
  obtain ⟨J,G,jf,gg,gf,v,cv,limit⟩ := repair hr hm room
  refine ⟨J,G,jf,gg,gf,v,cv,RFSpread.exact_price hm mn Fintype.card_pos price ?_⟩
  rw [←mul_assoc, ←mul_assoc (m+1),mul_pow _ b,mul_pow _ b,mul_right_comm,mul_right_comm _ _ (Fintype.card G)]
  exact Nat.mul_le_mul_right _ limit

end
end TruthMines.Results.QaryPartitions
