module

public import TruthMines.Results.MultisectionRigidity.Statement
import TruthMines.Results.MultisectionRigidity.Contacts
import TruthMines.Results.MultisectionRigidity.Traces
import TruthMines.Results.MultisectionRigidity.Jets
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Descent of each cluster

The simultaneous induction has two parts at each positive order. First use
the unseparated traces to bound the difference of any two sheets in one
cluster. This difference gives a derivation, so the twisted vanishing implies
agreement at the next order. Only then apply the unequal-weight test to
extend the common approximation on each chart.
-/

namespace TruthMines.Results.MultisectionRigidity

open PowerSeries

variable {k K L ι : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {f g : K →ₐ[k] L} {m n r : ℕ}
  {φ : Fin m → K⟦X⟧ →ₐ[k] L⟦X⟧} {ψ : Fin n → K⟦X⟧ →ₐ[k] L⟦X⟧}
  {A : ι → Subalgebra k L⟦X⟧} {B : ι → Subalgebra k K⟦X⟧} {d : ι → L}

private def Jets (A : ι → Subalgebra k L⟦X⟧) (B : ι → Subalgebra k K⟦X⟧)
    (r : ℕ) (φ : Fin m → K⟦X⟧ →ₐ[k] L⟦X⟧) : Prop :=
  (∀ i j, Agree r (φ i) (φ j)) ∧ (∀ v, ∀ b ∈ B v, Approx r (A v) φ b)

private lemma Jets.limit (hA : ∀ v, CompleteChart (A v))
    (h : ∀ r, Jets A B (r+1) φ) : IsRepeatedGraph A B φ := by
  refine ⟨fun i j => Agree.limit (fun r => (h r).1 i j), fun i v b hb => ?_⟩
  apply (hA v).2.2
  rintro (_ | r)
  · exact ⟨0, (A v).zero_mem, by simp⟩
  · obtain ⟨a, ha, e⟩ := (h r).2 v b hb
    exact ⟨a, ha, e i⟩

private lemma Jets.start (hφ : ∀ i, Lifts f (φ i))
    (hf : ∀ v, ∀ b ∈ special (B v), f b ∈ special (A v)) : Jets A B 1 φ :=
  ⟨fun i j => Agree.start (hφ i) (hφ j), fun v b hb =>
    Approx.start hφ (hf v _ (special_iff.mpr ⟨b, hb, rfl⟩))⟩

variable [CharZero k]

private lemma advanceJets (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (hr : 0 < r)
    (hA : ∀ v, CompleteChart (A v))
    (hc : ∀ v, SimpleContact (special (A v)) (special (B v)) f g (d v))
    (hf : NoTwistedFields A B d f) (hg : NoTwistedFields A B d g)
    (hφ : ∀ i, Lifts f (φ i)) (hψ : ∀ j, Lifts g (ψ j))
    (ht : ∀ v, ∀ b ∈ B v, (∑ i, φ i b) + (∑ j, ψ j b) ∈ A v)
    (hx : Jets A B r φ) (hy : Jets A B r ψ) :
    Jets A B (r+1) φ ∧ Jets A B (r+1) ψ := by
  have moments : ∀ v, ∀ b ∈ B v,
      RegularMoments (A v) (fun i => φ i b) (fun j => ψ j b) := by
    intro v b hb l
    simpa only [map_pow] using ht v (b ^ l) ((B v).pow_mem hb l)
  have integral : ∀ v, ∀ b ∈ B v,
      (∀ i j, IsIntegral (special (A v))
        ((g (constantCoeff b) - f (constantCoeff b)) * leading r (φ i) (φ j) b)) ∧
      (∀ i j, IsIntegral (special (A v))
        ((g (constantCoeff b) - f (constantCoeff b)) * leading r (ψ i) (ψ j) b)) := by
    intro v b hb
    obtain ⟨a, ha, ea, p, hp⟩ := (hx.2 v b hb).data hr hm hφ
    obtain ⟨c, hc', ec, q, hq⟩ := (hy.2 v b hb).data hr hn hψ
    obtain ⟨h₁, h₂⟩ := integralDisplacements hr (hA v) (moments v b hb) ha hc' hp hq
    rw [← ea, ← ec]
    constructor
    · intro i j
      rw [leading_eq (hp i) (hp j), mul_sub]
      exact (h₁ i).sub (h₁ j)
    · intro i j
      rw [leading_eq (hq i) (hq j), mul_sub]
      exact (h₂ i).sub (h₂ j)
  have ex : ∀ i j, Agree (r+1) (φ i) (φ j) :=
    fun i j => (hx.1 i j).advance (hφ i) (hφ j) hf hc
      (fun v b hb _ => (integral v b hb).1 i j)
  have ey : ∀ i j, Agree (r+1) (ψ i) (ψ j) :=
    fun i j => (hy.1 i j).advance (hψ i) (hψ j) hg hc
      (fun v b hb _ => (integral v b hb).2 i j)
  have reg : ∀ v, ∀ b ∈ B v, Approx (r+1) (A v) φ b ∧ Approx (r+1) (A v) ψ b := by
    intro v
    refine (hc v).test (P := fun b => Approx (r+1) (A v) φ b ∧ Approx (r+1) (A v) ψ b) ?_ ?_
    · exact fun _ _ u w => ⟨u.1.sub w.1, u.2.sub w.2⟩
    intro b hb hs
    obtain ⟨a, ha, ea, p, hp⟩ := (hx.2 v b hb).data hr hm hφ
    obtain ⟨c, hc', ec, q, hq⟩ := (hy.2 v b hb).data hr hn hψ
    obtain ⟨P, hP⟩ := constantDisplacement hm ex hp
    obtain ⟨Q, hQ⟩ := constantDisplacement hn ey hq
    rw [← ea, ← ec] at hs
    obtain ⟨u, w⟩ := regularDisplacements hm hn hmn hr (hA v) (moments v b hb) ha hc'
      hp hq hP hQ (hs.clear (hc v))
    exact ⟨Approx.advance (hA v) ha hp hP u, Approx.advance (hA v) hc' hq hQ w⟩
  exact ⟨⟨ex, fun v b hb => (reg v b hb).1⟩, ⟨ey, fun v b hb => (reg v b hb).2⟩⟩

public theorem main : Claim.main := by
  intro k K L ι _ _ _ _ _ _ m n hm hn hmn A B d f g hA hc hf hg φ ψ hφ hψ ht
  have h : ∀ r, Jets A B (r+1) φ ∧ Jets A B (r+1) ψ := by
    intro r
    induction r with
    | zero =>
      exact ⟨Jets.start hφ (fun v b hb => ((hc v).2.2.1 b hb).1),
        Jets.start hψ (fun v b hb => ((hc v).2.2.1 b hb).2.1)⟩
    | succ r ih =>
      exact advanceJets hm hn hmn (Nat.succ_pos _) hA hc hf hg hφ hψ ht ih.1 ih.2
  exact ⟨Jets.limit hA (fun r => (h r).1), Jets.limit hA (fun r => (h r).2)⟩

end TruthMines.Results.MultisectionRigidity
