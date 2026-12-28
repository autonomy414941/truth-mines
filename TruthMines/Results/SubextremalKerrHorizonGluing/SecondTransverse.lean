module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullRun
public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportCoefficients

/-!
# The Sobolev hierarchy through second transverse order
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s r : ℕ} {I : X → VacuumJetInitialData4} {J K : X → DoubleNullJetData4}
    {a : X → ℝ}

/-! ## The characteristic Sobolev scale at the initial cut -/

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

/-! ## Torsion and first transverse derivative in the Sobolev scale -/

namespace History

lemma forcing1 (h : History P s J) (hs : 9 ≤ s) :
    VRep P (s-1) (fun x => stage1ODE_F4 (J x)) := by
  have v := ((h.coeff.lapse.lower (r := s-1) (by omega)).squared).scale (-4)
  intro i
  fin_cases i
  · exact v.mul ((h.orders.ricci hs 1 2).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 1 3).rep _ (by simp; omega))

lemma firstSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-1) (fun x => evolve P (a x)
      (stage1ODE_A4 (J x).Ω₀ (J x).g22 (J x).g23 (J x).g33)
      (stage1ODE_F4 (J x)) (stage1ODE_y0 (I x) (J x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing1 hs) (hi.initialShift h hs) ?_ ?_
  · unfold stage1ODE_A4
    apply MRep.matrix
    intro i j
    by_cases e : i = j
    · simp only [e, ↓reduceIte]
      exact h.coeff.drift.lower (by omega)
    · simp only [e, ↓reduceIte]
      exact Rep.const 0
  · intro x z
    simp only [stage1ODE_A4,matFinCLMField,stage1Drift4,projH4_idem]
  · intro x z
    funext i
    simp only [stage1ODE_F4,projH4_idem,h.fixed.lapse x z]

lemma shift {p : Vector 2 X} (h : History P s J) (hs : 9 ≤ s)
    (hp : VRep P (s-1) p) :
    History P s (fun x => setShift (J x) (p x)) := by
  have c := h.coeff.lower (r := s-1) (by omega)
  have h₁ := ((c.yy.mul (hp 0)).sub (c.xy.mul (hp 1))).neg.div c.determinant c.det
  have h₂ := ((c.xy.neg.mul (hp 0)).add (c.xx.mul (hp 1))).neg.div c.determinant c.det
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,at_order (d := 1) (by omega) h₁, at_order (d := 1) (by omega) h₂,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

theorem first (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step1 P (a x) (I x) (J x)) :=
  h.shift hs (h.firstSystem hs hi ha ha₀)

lemma forcing2 (h : History P s J) (hs : 9 ≤ s) :
    VRep P (s-2) (fun x => stage2ODE_F4 (J x)) := by
  have v := ((h.coeff.lapse.lower (r := s-2) (by omega)).squared).scale (-2)
  intro i
  fin_cases i
  · exact v.mul ((h.orders.ricci hs 2 2).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 2 3).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 3 3).rep _ (by simp; omega))

lemma secondSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-2) (fun x => evolve P (a x)
      (stage2ODE_A4 (J x).g22 (J x).g23 (J x).g33)
      (stage2ODE_F4 (J x)) (stage2ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing2 hs) (hi.initialK hs) ?_ ?_
  · exact MRep.matrix ((h.coeff.lower (by omega)).kMatrix)
  · intro x z
    simp only [stage2ODE_A4,matFinCLMField,stage2ODE_Mat4,projH4_idem]
  · intro x z
    funext i
    simp only [stage2ODE_F4,projH4_idem,h.fixed.lapse x z]

theorem second (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step2 P (a x) (I x) (J x)) := by
  have hk := h.secondSystem hs hi ha ha₀
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,
      at_order (d := 2) (by omega) (hk 0),at_order (d := 2) (by omega) (hk 1),
      at_order (d := 2) (by omega) (hk 2),
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

end History

/-! ## Lapse transport and the algebraic shift constraint -/

namespace History

lemma thirdSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-2) (fun x => evolve P (a x) zeroFin1ODE_A4
      (stage3ODE_F4 (J x)) (stage3ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ MRep.zero ?_ ?_ (fun _ _ => rfl) ?_
  · exact fun _ => ((h.orders.ricci hs 0 1).rep (s-2) (by simp; omega)).scale (1/2)
  · exact fun _ => (hi.w1.rep (s-2) (by omega)).proj
  · intro x z
    funext i
    simp only [stage3ODE_F4,projH4_idem]

theorem third (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step3 P (a x) (I x) (J x)) := by
  have hw := h.thirdSystem hs hi ha ha₀ 0
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      at_order (d := 2) (by omega) hw,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma solveShift {u v : Field X} (h : History P s J) (hr : r ≤ s)
    (hu : Rep P r u) (hv : Rep P r v) :
    Rep P r (fun x z => -4 * ((J x).Ω₀ z)^2 *
      ((J x).g33 z * u x z - (J x).g23 z * v x z) /
        ((J x).g22 z * (J x).g33 z - ((J x).g23 z)^2)) ∧
    Rep P r (fun x z => -4 * ((J x).Ω₀ z)^2 *
      (-(J x).g23 z * u x z + (J x).g22 z * v x z) /
        ((J x).g22 z * (J x).g33 z - ((J x).g23 z)^2)) := by
  have c := h.coeff.lower hr
  have m := c.lapse.squared.scale (-4)
  exact ⟨(m.mul ((c.yy.mul hu).sub (c.xy.mul hv))).div c.determinant c.det,
    (m.mul ((c.xy.neg.mul hu).add (c.xx.mul hv))).div c.determinant c.det⟩

theorem fourth (h : History P s J) (hs : 9 ≤ s) :
    History P s (fun x => solveVacuumStage4 (J x)) := by
  have hu := (h.orders.ricci hs 0 2).rep (s-3) (by simp; omega)
  have hv := (h.orders.ricci hs 0 3).rep (s-3) (by simp; omega)
  have hh := h.solveShift (by omega) hu hv
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,h.orders.w1,
      at_order (d := 3) (by omega) hh.1,at_order (d := 3) (by omega) hh.2,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma tau (h : History P s J) (hs : 9 ≤ s) :
    Rep P (s-4) (fun x => stage4Tau2 (J x)) :=
  (h.orders.ricci hs 0 0).rep (s-4) (by simp; omega)

end History

/-! ## The second transverse metric and the last algebraic constraints -/

namespace History

lemma forcing5 (h : History P s J) (k : History P s K) (hs : 9 ≤ s) :
    VRep P (s-4) (fun x => stage5ODE_F4 (J x) (K x)) := by
  have c := k.coeff.lower (r := s-4) (by omega)
  have v := c.lapse.squared.scale (-2)
  have p := (h.tau hs).scale (1/2)
  have u := (k.orders.incoming hs 2 2).rep (s-4) (by simp; omega)
  have w := (k.orders.incoming hs 2 3).rep (s-4) (by simp; omega)
  intro i
  fin_cases i
  · exact (v.mul u).sub (p.mul c.dxx.proj)
  · exact (v.mul w).add (p.mul (c.dxy.proj.sub
      (((c.xy.scale 2).mul c.dxx.proj).div c.xx c.elliptic)))

lemma fifthSystem (h : History P s J) (k : History P s K) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-4) (fun x => evolve P (a x)
      (stage5ODE_A4 (K x).g22 (K x).g23 (K x).g33)
      (stage5ODE_F4 (J x) (K x)) (stage5ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing5 k hs) (hi.initialH hs) ?_ ?_
  · exact MRep.matrix ((k.coeff.lower (by omega)).hMatrix)
  · intro x z
    simp only [stage5ODE_A4,matFinCLMField,stage5ODE_Mat4,projH4_idem]
  · intro x z
    funext i
    simp only [stage5ODE_F4,stage4Tau2,projH4_idem,k.fixed.lapse x z,
      k.fixed.xx x z,k.fixed.xy x z]

theorem fifth (h : History P s J) (k : History P s K) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step5 P (a x) (I x) (J x) (K x)) := by
  have c := k.coeff.lower (r := s-4) (by omega)
  have p := h.fifthSystem k hs hi ha ha₀
  have t := (c.determinant.scale 2).mul (h.tau hs)
  have hd := ((t.sub (c.yy.mul (p 0))).add ((c.xy.scale 2).mul (p 1))).div c.xx c.elliptic
  exact ⟨k.coeff,⟨k.fixed.lapse,k.fixed.xx,k.fixed.xy,k.fixed.yy⟩,
    ⟨k.orders.seed,k.orders.b12,k.orders.b13,k.orders.k22,k.orders.k23,k.orders.k33,
      k.orders.w1,k.orders.b22,k.orders.b23,at_order (d := 4) (by omega) (p 0),
      at_order (d := 4) (by omega) (p 1),at_order (d := 4) (by omega) hd,
      Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma sixthSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-4) (fun x => evolve P (a x) zeroFin1ODE_A4
      (stage6ODE_F4 (J x)) (stage6ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ MRep.zero ?_ ?_ (fun _ _ => rfl) ?_
  · exact fun _ => ((h.orders.incoming hs 0 1).rep (s-4) (by simp; omega)).scale (1/2)
  · exact fun _ => (hi.w2.rep (s-4) (by omega)).proj
  · intro x z
    funext i
    simp only [stage6ODE_F4,projH4_idem]

theorem sixth (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step6 P (a x) (I x) (J x)) := by
  have hw := h.sixthSystem hs hi ha ha₀ 0
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      h.orders.w1,h.orders.b22,h.orders.b23,h.orders.h22,h.orders.h23,h.orders.h33,
      at_order (d := 4) (by omega) hw,Order.zero,Order.zero,Order.zero⟩⟩

theorem finish (h : History P s J) (hs : 9 ≤ s) :
    History P s (fun x => solveVacuumStage78 (J x)) := by
  have hu := (h.orders.incoming hs 0 2).rep (s-5) (by simp; omega)
  have hv := (h.orders.incoming hs 0 3).rep (s-5) (by simp; omega)
  have hh := h.solveShift (by omega) hu hv
  have ht := ((h.orders.incoming hs 0 0).rep (s-6) (by simp; omega)).scale 2
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      h.orders.w1,h.orders.b22,h.orders.b23,h.orders.h22,h.orders.h23,h.orders.h33,h.orders.w2,
      at_order (d := 5) (by omega) hh.1,at_order (d := 5) (by omega) hh.2,
      at_order (d := 6) (by omega) ht⟩⟩

end History

/-- The full nonlinear hierarchy is smooth on the indicated scale.
The physical terminal data lose two angular derivatives at first transverse
order and four at second order. There is no further loss in transport. -/
theorem Initial.run (hi : Initial P s I) (hs : 9 ≤ s)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => Collar.run P (a x) (I x)) := by
  have h₁ := hi.start.first hs hi ha ha₀
  have h₂ := h₁.second hs hi ha ha₀
  have h₃ := h₂.third hs hi ha ha₀
  have h₄ := h₃.fourth hs
  have h₅ := h₃.fifth h₄ hs hi ha ha₀
  exact (h₅.sixth hs hi ha ha₀).finish hs

end TruthMines.SubextremalKerrHorizonGluing.Collar
