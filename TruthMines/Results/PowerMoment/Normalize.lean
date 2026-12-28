module

public import TruthMines.Results.PowerMoment.Units

/-! # Normalizing all three minors by a common denominator -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open TruthMines.Core.NumberTheory.AdelicPlaceCharges (contribution contribution_fin contribution_inf contribution_mean
  ord ord_dvd ord_nat int_le step_le_ord)
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type} {P : Packet ℓ K j β m}

structure Normal (P : Packet ℓ K j β m) (d : ℕ) where
  z : Fin m → Dirs
  N : Fin m → ℕ
  pos : ∀ i, 0 < N i
  eq : ∀ i k, P.w i k = (z i k:ℚ) / N i
  unit : ∀ (v : FinPlace ℚ) i, ∃ k, v.abv (z i k) = 1
  large : ∀ i, ∃ k, (d = 1 ∧ P.group.X^j ≤ (z i k).natAbs) ∨
    (d = 2 ∧ ∀ t, (P.x i t)^2 ≤ (z i k).natAbs)

lemma normalize (h : P.Correct d) : Nonempty (Normal P d) := by
  obtain ⟨hn,(⟨rfl,hh⟩|⟨rfl,hh⟩)⟩ := h
  · choose N z hp he hu hr using
      fun i => integral_relation ℓ (P.w i) (P.x i) (hn i) (hh i).1 (hh i).2
    refine ⟨z,N,hp,he,fun v i => unit_signed (hu i) v,fun i => ?_⟩
    obtain ⟨k,hk⟩ := (P.rep i).far _ (hr i)
    exact ⟨k,.inl ⟨rfl,hk⟩⟩
  · refine ⟨fun i k => (P.x i k:ℤ)^(ℓ-1), fun i => (P.x i 2)^(ℓ-1),
      fun i => pow_pos ((P.rep i).box 2).1 (ℓ-1),fun i k => ?_,fun v i => ?_,fun i => ?_⟩
    · simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using hh i k
    · obtain ⟨k,hk⟩ := (P.rep i).prim.unit v
      exact ⟨k,by rw [Int.cast_pow,Int.cast_natCast,map_pow,hk,one_pow]⟩
    · obtain ⟨k,_,hk⟩ := exists_max_image univ (P.x i) univ_nonempty
      refine ⟨k,.inr ⟨rfl,fun t => ?_⟩⟩
      simpa only [Int.natAbs_pow,Int.natAbs_natCast] using
        (Nat.pow_le_pow_left (hk t (mem_univ t)) 2).trans
          (Nat.pow_le_pow_right ((P.rep i).box k).1 (by have := P.group.degree; omega : 2 ≤ ℓ-1))

lemma Normal.nz [Fintype β] (n : Normal P d) (h : P.Good d) (i k) : n.z i k ≠ 0 := by
  intro he
  exact h.weights.1 i k (by rw [n.eq,he,Int.cast_zero,zero_div])

end PowerMoment
