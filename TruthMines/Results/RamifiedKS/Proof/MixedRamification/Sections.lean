module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Plot

/-!
# Restricting bihomogeneous sections to the analytic graph

The same finite cover controls all bidegrees. This gives a bound of
order d^n for polynomial functions of combined degree d on the graph.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n m d : ℕ} {I K T ι : Type} [Fintype I] [Fintype K]
variable {P : Coordinates I T} {Q : Coordinates K T} {π : Chart n → T}

def Homogeneous (m d : ℕ) (b : (I → ℂ) → (K → ℂ) → ℂ) : Prop :=
  ∀ r s x y, b (r • x) (s • y) = r^m * s^d * b x y

def Along (n : ℕ) (b : (I → ℂ) → (K → ℂ) → ℂ) : Prop :=
  ∀ (x : Chart n) (u : Chart n → I → ℂ) (v : Chart n → K → ℂ),
    (∀ i, AnalyticAt ℂ (fun z => u z i) x) → (∀ i, AnalyticAt ℂ (fun z => v z i) x) →
    AnalyticAt ℂ (fun z => b (u z) (v z)) x

variable (a : Cover P Q π) (b : ι → (I → ℂ) → (K → ℂ) → ℂ)
    (hm : ∀ i, Homogeneous m d (b i)) (ha : ∀ i, Along n (b i))

def Cover.sections (hg : ∀ i, Homogeneous m d (b i)) (hu : ∀ i, Along n (b i)) :
    LocalSections (fun t i => b i (P.val t) (Q.val t)) (↥a.centres) n (m+d) where
  radius j := a.radius j.val
  pos j := a.pos j.val
  base j z := π (j.val + z)
  covers t := by
    obtain ⟨x,hx,z,hz,e⟩ := a.covers t
    exact ⟨⟨x,hx⟩,z,hz,e⟩
  lift j i z := b i (a.left j.val z • P.val (π (j.val+z)))
    (a.right j.val z • Q.val (π (j.val+z)))
  analytic j i z hz := by
    obtain ⟨h₁,h₂⟩ := a.bounded j.val z hz
    exact hu i z _ _ h₁.2.2 h₂.2.2
  stretch j z hz := by
    obtain ⟨h₁,h₂⟩ := a.bounded j.val z hz
    refine ⟨a.left j.val z ^ m * a.right j.val z ^ d,?_,?_,fun i => hg i _ _ _ _⟩
    · rw [norm_mul,norm_pow,norm_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁.1) (one_le_pow₀ h₂.1)
    · rw [norm_mul,norm_pow,norm_pow,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁.2.1 _)
        (pow_le_pow_left₀ (norm_nonneg _) h₂.2.1 _) (by positivity) (by positivity)

include a hm ha

theorem Cover.relation [Fintype ι] (hb : ∀ t i, ‖b i (P.val t) (Q.val t)‖ ≤ 1)
    (h : a.centres.card * (m+d+1)^n < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ t, ∑ i, c i * b i (P.val t) (Q.val t) = 0 := by
  apply (a.sections b hm ha).dependent hb
  simpa only [Fintype.card_coe]

end Graph

end

end TruthMines.MixedRamification
