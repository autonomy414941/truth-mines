module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ClassicalData

/-!
# Realization by the vacuum flow with the Raychaudhuri constraint
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


structure Einstein (P : Patch) (r : ℕ) (J : DoubleNullJetData4) : Prop where
  cd : JetDataContDiffOn4 r P.lo P.hi J
  proj : JetDataProjInvOn4 (cylH4 P.lo P.hi) J
  lapse : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.Ω₀ z
  xx : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z
  det : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z * J.g33 z - J.g23 z^2
  ricci : ∀ z ∈ cylH4 P.lo P.hi, z 0 = 0 → ∀ i j, ricci4 (jetDoubleNullMetric4 J) z i j = 0
  cov : ∀ z ∈ cylH4 P.lo P.hi, z 0 = 0 → ∀ a i j, covDerivRicci4 (jetDoubleNullMetric4 J) z a i j = 0

lemma Einstein.normal {P : Patch} {r : ℕ} {J : DoubleNullJetData4} (h : Einstein P r J)
    (z : Vec4) (hz : z ∈ cylH4 P.lo P.hi) (h₀ : z 0 = 0) (i j : Fin 4) :
    pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J) u i j) z = 0 := by
  simpa only [covDerivRicci4,h.ricci z hz h₀,mul_zero,Finset.sum_const_zero,sub_zero]
    using h.cov z hz h₀ 0 i j

def Ray (P : Patch) (A : VacuumJetInitialData4) : Prop :=
  ∀ z ∈ cylH4 P.lo P.hi, z 0 = 0 → ricci4 (jetDoubleNullMetric4 (solveVacuumStage0 A)) z 1 1 = 0

structure Realizes (P : Patch) (r : ℕ) (a : ℝ) (A : VacuumJetInitialData4)
    (J : DoubleNullJetData4) : Prop extends Einstein P r J where
  seed : ∀ z, J.Ω₀ z = A.Ω₀ (projH4 z) ∧ J.g22 z = A.g22 (projH4 z) ∧
      J.g23 z = A.g23 (projH4 z) ∧ J.g33 z = A.g33 (projH4 z)
  start : ∀ z ∈ P.face, z 1 = a →
    J.b12 z = A.b12_init z ∧ J.b13 z = A.b13_init z ∧
    J.k22 z = A.k22_init z ∧ J.k23 z = A.k23_init z ∧ J.k33 z = A.k33_init z ∧
    J.w1 z = A.w1_init z ∧ J.h22 z = A.h22_init z ∧ J.h23 z = A.h23_init z ∧
    J.w2 z = A.w2_init z


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s r : ℕ} {I : X → VacuumJetInitialData4} {J K : X → DoubleNullJetData4}
    {a : X → ℝ}

lemma realize_flow (hr : 3 ≤ r) {t : ℝ} (ht : t ∈ Ioo P.lo P.hi)
    (A : VacuumJetInitialData4)
    (hc : VacuumJetInitialContDiffOn4 (r+17) P.lo P.hi (restrictInitial A))
    (hp : Positive P (restrictInitial A)) (hy : Ray P A) :
    Realizes P r t A (flow P t A) := by
  obtain ⟨hl,hx,hd⟩ := hp
  have hy' : Ray P (restrictInitial A) := by
    unfold Ray
    rw [stage_zero_restrict]
    exact hy
  obtain ⟨hc',hs,hz,hi,hric,hcov⟩ :=
    solveDoubleNullVacuumJet_spec hr ht _ hc hl hx hd hy'
  rw [flow,run_eq (P := P) ht _ hc hl hx hd]
  refine ⟨⟨hc',?_,?_,?_,?_,hric,hcov⟩,?_,?_⟩
  · intro z _
    refine ⟨?_,?_,?_,?_,hz z⟩
    all_goals simp only [(hs _).1,(hs _).2.1,(hs _).2.2.1,(hs _).2.2.2,projH4_idem]
  · intro z h
    rw [(hs z).1]
    exact hl _ (projH4_mem_cylH4.mpr h)
  · intro z h
    rw [(hs z).2.1]
    exact hx _ (projH4_mem_cylH4.mpr h)
  · intro z h
    rw [(hs z).2.1,(hs z).2.2.1,(hs z).2.2.2]
    exact hd _ (projH4_mem_cylH4.mpr h)
  · intro z
    simpa only [restrictInitial,projH4_idem] using hs z
  · intro z h ht'
    simpa only [restrictInitial,projH4_eq_self h.2] using hi z h.1 h.2 ht'

theorem Initial.realize (hi : Initial P s I) (hr : 3 ≤ r) (hs : r+21 ≤ s)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi)
    (hy : ∀ᶠ x in 𝓝 0, Ray P (I x)) :
    History P s (fun x => Collar.flow P (a x) (I x)) ∧
      ∀ᶠ x in 𝓝 0, Realizes P r (a x) (I x) (Collar.flow P (a x) (I x)) := by
  refine ⟨hi.flow (by omega) ha ha₀,?_⟩
  filter_upwards [hi.regular (r := r+17) (by omega),hi.positive,hy,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)] with x hc hp hray ht
  exact realize_flow hr ht _ hc hp hray

end TruthMines.SubextremalKerrHorizonGluing.Collar
