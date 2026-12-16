module

public import TruthMines.OddFuglede.Transfer

/-!
# Choosing a tiling complement before the spatial set

The extra projection invariant distinguishes two possible coset descents.
It records separation modulo the prime power when the other prime is
absent from the cardinality.
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

structure Certificate (N m r : ℕ) {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (A : I → ℤ) (B : J → ℤ) (D : L → ℤ) : Prop where
  complete : Complete N A D
  project : ¬ r ∣ Fintype.card J → Sep m A ∧ Sep m B
  recover : Pair ℂ N A B

def Works (K : Type) [Field K] (N m r : ℕ) {J L : Type} [Fintype J] [Fintype L]
    (B : J → ℤ) (D : L → ℤ) : Prop :=
  ∀ {I : Type} [Fintype I] (A : I → ℤ), Pair K N A B →
    Certificate N m r A B D

def Uniform (K : Type) [Field K] (N m r : ℕ) {J : Type} [Fintype J] (B : J → ℤ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (D : L → ℤ), Works K N m r B D

lemma Uniform.flatB [NeZero p] (hf : Flat p B)
    (ih : Uniform K (r*m) m r (down p B)) :
    Uniform K (p*(r*m)) (p*m) r B := by
  obtain ⟨L, _, D, hd⟩ := ih
  refine ⟨L × ZMod p, inferInstance, spread p (r*m) D, ?_⟩
  intro I _ A h
  obtain ⟨hc, hs, ht⟩ := hd A (h.flip.lower hf).flip
  exact ⟨hc.expand (Nat.pos_of_mul_pos_left h.pos).ne', fun hk =>
    ⟨(hs hk).1.smaller (dvd_mul_left _ _), (hs hk).2.up hf⟩, (h.flip.cosetTransfer hf ht.flip).flip⟩

lemma Uniform.flatA [NeZero p] (hf : ∀ {I : Type} [Fintype I] (A : I → ℤ),
    Pair K (p*(r*m)) A B → Flat p A)
    (ih : Uniform K (r*m) m r B) :
    Uniform K (p*(r*m)) (p*m) r B := by
  obtain ⟨L, _, D, hd⟩ := ih
  refine ⟨L × ZMod p, inferInstance, spread p 1 (raiseD p D), ?_⟩
  intro I _ A h
  obtain ⟨hc, hs, ht⟩ := hd _ (h.lower (hf A h))
  exact ⟨hc.inflate (hf A h), fun hk =>
    ⟨(hs hk).1.up (hf A h), (hs hk).2.smaller (dvd_mul_left _ _)⟩, h.cosetTransfer (hf A h) ht⟩

lemma Uniform.fullB [NeZero p] (hpr : p.Coprime r) (hf : Cycles p (r*m) B)
    (ih : Uniform K (r*m) m r (short (r*m) B)) :
    Uniform K (p*(r*m)) (p*m) r B := by
  obtain ⟨L, _, D, hd⟩ := ih
  refine ⟨L, inferInstance, raiseD p D, ?_⟩
  intro I _ A h
  have H (u : ZMod p) := hd _ (h.reduce hf u)
  refine ⟨Complete.classes (fun u => (H u).1), fun hk => ?_, h.cycleTransfer hf (fun u => (H u).3)⟩
  rw [hf.count (Nat.pos_of_mul_pos_left h.pos).ne' h.flip.sep] at hk
  have ht : ¬r ∣ Fintype.card (packet (r*m) B) := fun e => hk (dvd_mul_of_dvd_left e _)
  exact ⟨Sep.classes (fun u => ((H u).2 ht).1), Sep.compact hpr h.flip.sep ((H 0).2 ht).2⟩

lemma Uniform.fullA [NeZero p] (hpr : p.Coprime r)
    (hf : ∀ {I : Type} [Fintype I] (A : I → ℤ), Pair K (p*(r*m)) A B → Cycles p (r*m) A)
    (ih : ∀ u, Uniform K (r*m) m r (child p B u)) :
    Uniform K (p*(r*m)) (p*m) r B := by
  obtain ⟨L, _, D, hd⟩ := ih 0
  refine ⟨L, inferInstance, D, ?_⟩
  intro I _ A h
  have hm := (Nat.pos_of_mul_pos_left h.pos).ne'
  have hc := hf A h
  have H (u : ZMod p) := (h.flip.reduce hc u).flip
  obtain ⟨h0, hs, _⟩ := hd _ (H 0)
  have ht0 (u : ZMod p) : Pair ℂ (r*m) (child p B u) (short (r*m) A) := by
    obtain ⟨_, _, _, hu⟩ := ih u
    exact (hu _ (H u)).3.flip
  refine ⟨h0.packets hm hc h.sep, fun hk => ?_, (h.flip.cycleTransfer hc ht0).flip⟩
  rw [← h.card, hc.count hm h.sep] at hk
  have ht (u : ZMod p) : ¬r ∣ Fintype.card (Class p B u) := by
    rw [← (H u).card]
    exact fun e => hk (dvd_mul_of_dvd_left e _)
  refine ⟨Sep.compact hpr h.sep (hs (ht 0)).1, Sep.classes fun u => ?_⟩
  obtain ⟨_, _, _, hu⟩ := ih u
  exact ((hu _ (H u)).2 (ht u)).2

end TruthMines.OddFuglede
