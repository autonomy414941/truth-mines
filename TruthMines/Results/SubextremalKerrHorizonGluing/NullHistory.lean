module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullRun
public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportCoefficients

/-!
# The characteristic Sobolev scale at the initial cut
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s r : ℕ} {I : X → VacuumJetInitialData4} {J K : X → DoubleNullJetData4}
    {a : X → ℝ}

structure Initial (P : Patch) (s : ℕ) (I : X → VacuumJetInitialData4) : Prop where
  seed : Seed P s (fun x => (I x).Ω₀) (fun x => (I x).g22)
    (fun x => (I x).g23) (fun x => (I x).g33)
  b12 : Order P s 1 (fun x => (I x).b12_init)
  b13 : Order P s 1 (fun x => (I x).b13_init)
  k22 : Order P s 2 (fun x => (I x).k22_init)
  k23 : Order P s 2 (fun x => (I x).k23_init)
  k33 : Order P s 2 (fun x => (I x).k33_init)
  w1 : Order P s 2 (fun x => (I x).w1_init)
  h22 : Order P s 4 (fun x => (I x).h22_init)
  h23 : Order P s 4 (fun x => (I x).h23_init)
  w2 : Order P s 4 (fun x => (I x).w2_init)

structure Invariant (J : X → DoubleNullJetData4) : Prop where
  lapse : Fixed (fun x => (J x).Ω₀)
  xx : Fixed (fun x => (J x).g22)
  xy : Fixed (fun x => (J x).g23)
  yy : Fixed (fun x => (J x).g33)

structure History (P : Patch) (s : ℕ) (J : X → DoubleNullJetData4) : Prop where
  coeff : Coeff P s (fun x => (J x).Ω₀) (fun x => (J x).g22)
    (fun x => (J x).g23) (fun x => (J x).g33)
  fixed : Invariant J
  orders : Profile P s J

theorem Initial.start (h : Initial P s I) :
    History P s (fun x => solveVacuumStage0 (I x)) := by
  refine ⟨h.seed.projected, ⟨?_, ?_, ?_, ?_⟩, ⟨h.seed.projected.seed,
    Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
    Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩
  all_goals intro x z; simp only [solveVacuumStage0,stage0JetData4,projH4_idem]

lemma at_order {d : ℕ} (hd : d ≤ s) {f : Field X} (hf : Rep P (s-d) f) :
    Order P s (d : ℤ) f := Order.of_rep hf (by omega) (by omega)

lemma Initial.initialShift (hi : Initial P s I) (h : History P s J) (hs : 9 ≤ s) :
    VRep P (s-1) (fun x => stage1ODE_y0 (I x) (J x)) := by
  have hu := (hi.b12.rep (s-1) (by omega)).proj
  have hv := (hi.b13.rep (s-1) (by omega)).proj
  have c := h.coeff.lower (r := s-1) (by omega)
  intro i
  fin_cases i
  · exact ((c.xx.mul hu).add (c.xy.mul hv)).neg
  · exact ((c.xy.mul hu).add (c.yy.mul hv)).neg

lemma Initial.initialK (hi : Initial P s I) (hs : 9 ≤ s) :
    VRep P (s-2) (fun x => stage2ODE_y0 (I x)) := by
  intro i
  fin_cases i
  · exact (hi.k22.rep (s-2) (by omega)).proj
  · exact (hi.k23.rep (s-2) (by omega)).proj
  · exact (hi.k33.rep (s-2) (by omega)).proj

lemma Initial.initialH (hi : Initial P s I) (hs : 9 ≤ s) :
    VRep P (s-4) (fun x => stage5ODE_y0 (I x)) := by
  intro i
  fin_cases i
  · exact (hi.h22.rep (s-4) (by omega)).proj
  · exact (hi.h23.rep (s-4) (by omega)).proj

end TruthMines.SubextremalKerrHorizonGluing.Collar
