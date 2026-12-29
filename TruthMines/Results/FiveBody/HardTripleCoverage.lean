module

public import TruthMines.Results.FiveBody.EntrySlabs

/-!
# Hard and Triple Coverage and Visit Scaling

Matched pairs, primary/direct caps, second-pair geometry/charge, immediate charge, residual bounds, hard coverage, triple chart/choice/coverage, impact cap, and visit scaling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Admissible pair groupings and uniform binary bounds

An admissible pair is either matched at distance v⁻² or made up of
two single particles. The second choice permits a wider separation
window while keeping the velocity of the center under control.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

def Matched (v : ℝ) (x : Config ι) (i j : ι) : Prop :=
  ‖x j-x i‖ ≤ 1/v^2 ∨ (Alone (1/v^2) x i ∧ Alone (1/v^2) x j)

def budgetPair (ι : Type*) [Fintype ι] (m : PairMass) (B U G : ℝ) :=
  m.μ^2 * ((pairedEnergy ι m 1 B U * G + m.a*m.b)/(m.μ/2))

lemma paired_scale (ι : Type*) [Fintype ι] (m : PairMass) (B U : ℝ) (_hv : 0 < v) :
    pairedEnergy ι m (1/v^2) (B*v^2) (U*v) = pairedEnergy ι m 1 B U * v^2 := by
  rw [pairedEnergy,pairedEnergy,max_mul_of_nonneg _ _ (sq_nonneg _)]
  congr 1
  · unfold allowance
    ring
  · rw [div_one,one_div,div_inv_eq_mul]
    ring

structure MatchedCap (hm : ∀ i, 0 < M i) (B U G N : ℝ) : Prop where
  base : 1 ≤ G
  ceiling : G ≤ N
  pairs : ∀ i j, budgetPair ι (massesAt hm i j) B U G ≤ N
  relative : ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ N

lemma Matched.far {x : Config ι} (h : Matched v x i j)
    {y : Config ι} (hg : Guard hm (1/v^2) B x y) (hij : i ≠ j) {a : ι} (hi : i ≠ a) (hj : j ≠ a) :
    1/v^2 ≤ ‖x a-x i‖ ∧ 1/v^2 ≤ ‖x a-x j‖ := by
  rcases h with he|⟨he,hf⟩
  · exact hg.others_far hij he hi hj
  · exact ⟨he _ hi,hf _ hj⟩

lemma matched_cap_eventually [DecidableEq ι] (hm : ∀ i, 0 < M i) (B U : ℝ) (hg : 1 ≤ G) :
    ∀ᶠ N in atTop, MatchedCap hm B U G N := by
  have hh : ∀ᶠ N : ℝ in atTop, ∀ i j, budgetPair ι (massesAt hm i j) B U G ≤ N :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hr : ∀ᶠ N : ℝ in atTop, ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ N :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop G,hh,hr] with N hn hp ht
  exact ⟨hg,hn,hp,ht⟩

variable [DecidableEq ι]

lemma Sample.matched_pair (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (hij : i ≠ j) (ha : Matched v (q t) i j) (hx : ‖q t j-q t i‖ ≤ G/v^2) :
    let m := massesAt hm i j
    ‖m.center (u t i) (u t j)‖ ≤ U*v ∧
    ‖q t j-q t i‖ * ‖m.μ • (u t j-u t i)‖^2 ≤ N := by
  let m := massesAt hm i j
  obtain ⟨he,hp⟩ := s.guard.controlled s.velocity hij ha
  have hv := s.positive
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (s.guard.free.ne hij.symm))
  have hz := m.relative_bound hh hx hp
  rw [paired_scale ι m B U hv,show pairedEnergy ι m 1 B U * v^2 * (G/v^2) =
    pairedEnergy ι m 1 B U * G by field_simp] at hz
  refine ⟨he,le_trans ?_ (hn.pairs i j)⟩
  change _ ≤ budgetPair ι m B U G
  rw [norm_smul,Real.norm_of_nonneg m.μ_pos.le,mul_pow, budgetPair]
  rw [mul_comm ‖q t j-q t i‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

end

/-!
## Choosing the second binary, if present, with the primary pair fixed
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

def Primary (p : Fin 5 ≃ ι) (G v : ℝ) (x : Config ι) :=
  Matched v x (p 0) (p 1) ∧ ‖x (p 1)-x (p 0)‖ ≤ G/v^2

def Second (p : Fin 5 ≃ ι) (v : ℝ) (x : Config ι) :=
  Alone (1/v^2) x (p 2) ∧ ‖x (p 4)-x (p 3)‖ ≤ 1/v^2

variable [DecidableEq ι]

lemma Sample.primary (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Primary p G v (q t)) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖(X.binary m).u t‖ ≤ U*v ∧ Core X m t (N/v^2) (N/v) := by
  have hh := s.matched_pair hn (p.injective.ne (by decide)) ha.1 ha.2
  have he := (div_le_div_of_nonneg_right hn.ceiling (sq_nonneg v))
  exact ⟨hh.1,bounded_core s.positive (zero_lt_one.trans_le (hn.base.trans hn.ceiling))
    ((le_div_iff₀ (sq_pos_of_pos s.positive)).mp (ha.2.trans he)) hh.2⟩

lemma Sample.secondary (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Second p v (q t)) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖m.outer.center (X.left.u t) (X.right.u t)‖ ≤ U*v ∧ OtherCore X m t N v := by
  have hh := s.matched_pair hn (p.injective.ne (by decide : (3:Fin 5) ≠ 4))
    (Or.inl ha.2) (ha.2.trans (div_le_div_of_nonneg_right hn.base (sq_nonneg v)))
  exact ⟨hh.1,norm_pos_iff.mpr (sub_ne_zero.mpr (s.guard.free.ne
    (p.injective.ne (by decide : (4:Fin 5) ≠ 3)))),
    ((le_div_iff₀' (sq_pos_of_pos s.positive)).mp ha.2).trans (hn.base.trans hn.ceiling),
    (mul_comm _ _).le.trans hh.2⟩

lemma Sample.classify (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Primary p G v (q t)) :
    (labeled q u p).Speeds (labelMasses M hm p) (U*v) t ∨
    ∃ f : Fin 5 ≃ ι, f 0 = p 0 ∧ f 1 = p 1 ∧ Second f v (q t) := by
  have hij := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  by_cases hh : ∃ a b, p 0 ≠ a ∧ p 1 ≠ a ∧ p 0 ≠ b ∧ p 1 ≠ b ∧ a ≠ b ∧
      ‖q t b-q t a‖ < 1/v^2
  · obtain ⟨a,b,ha₀,ha₁,hb₀,hb₁,hab,he⟩ := hh
    obtain ⟨f,h₀,h₁,rfl,rfl⟩ := order_disjoint p hij ha₀ ha₁ hb₀ hb₁ hab
    have hc : Matched v (q t) (f 0) (f 1) := by rw [h₀,h₁]; exact ha.1
    have h₁' := hc.far s.guard (f.injective.ne (by decide))
      (f.injective.ne (by decide : (0:Fin 5) ≠ 2)) (f.injective.ne (by decide))
    have h₂' := s.guard.others_far hab he.le (f.injective.ne (by decide : (3:Fin 5) ≠ 2))
      (f.injective.ne (by decide))
    refine Or.inr ⟨f,h₀,h₁,?_,he.le⟩
    intro a hne
    obtain ⟨j,rfl⟩ := f.surjective a
    rw [norm_sub_rev]
    fin_cases j
    · exact h₁'.1
    · exact h₁'.2
    · exact (hne rfl).elim
    · exact h₂'.1
    · exact h₂'.2
  · have hs (a : ι) (h₀ : p 0 ≠ a) (h₁ : p 1 ≠ a) : ‖u t a‖ ≤ U*v := by
      apply s.velocity.single s.guard
      intro b hab
      by_cases h : p 0 = b
      · rw [← h,norm_sub_rev]; exact (ha.1.far s.guard hij h₀ h₁).1
      by_cases h' : p 1 = b
      · rw [← h',norm_sub_rev]; exact (ha.1.far s.guard hij h₀ h₁).2
      exact le_of_not_gt fun he => hh ⟨a,b,h₀,h₁,h,h',hab,he⟩
    exact Or.inl ⟨(s.primary hn ha).1,hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide))⟩

end

/-!
## Common fixed bounds and the two direct rates

The second rate includes the actual relative speed of the nominated
third particle, which may belong to a second tight pair.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

structure DirectCap (hm : ∀ i, 0 < M i) (E U G N F : ℝ) : Prop where
  fixed : 4 ≤ F
  coefficient : N ≤ F
  velocity : 2*U ≤ F
  triple : U*G^4 ≤ F
  positions : 2*(E+3*(1+E*U)) ≤ F
  labels : ∀ p, let m := labelMasses M hm p
    CenterCap hm p E F ∧ OuterScale m U F ∧ m.outer.μ⁻¹ ≤ F ∧
    m.pair.μ+m.triple.μ ≤ F

lemma direct_cap_eventually [DecidableEq ι] (hm : ∀ i, 0 < M i) (E U G N : ℝ) :
    ∀ᶠ F in atTop, DirectCap hm E U G N F := by
  have hh : ∀ᶠ F : ℝ in atTop, ∀ p, let m := labelMasses M hm p
      CenterCap hm p E F ∧ OuterScale m U F ∧ m.outer.μ⁻¹ ≤ F ∧
      m.pair.μ+m.triple.μ ≤ F := by
    refine eventually_all.mpr fun p => ?_
    exact (center_cap_eventually hm p E).and
      ((outer_scale_eventually _ U).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop N,eventually_ge_atTop (2*U),
    eventually_ge_atTop (U*G^4),eventually_ge_atTop (2*(E+3*(1+E*U))),hh]
    with F hf hn hu hg hr h
  exact ⟨hf,hn,hu,hg,hr,h⟩

def DirectCharge (F v D Y : ℝ) (g : ENNReal) :=
  ENNReal.ofReal (directRate F v D) ≤ g ∧ ENNReal.ofReal (Y/D^4/v^6) ≤ g

lemma direct_charge {W Y : ℝ} {g : ENNReal} (hv : 0 < v) (hd : 0 < D)
    (hf : 0 < F) (hw : 1 ≤ W) (hy : Y ≤ F*v*W)
    (hg : ENNReal.ofReal (directRate F v D * W) ≤ g) :
    DirectCharge F v D Y g := by
  refine ⟨(ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
    (by unfold directRate; positivity) hw)).trans hg,?_⟩
  apply le_trans _ hg
  apply ENNReal.ofReal_le_ofReal
  rw [directRate,show F/(v^5 * D^4) * W = F*v*W/D^4/v^6 by field_simp]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hy (by positivity)) (by positivity)

lemma direct_time (hv : 0 < v) (_hu : 0 < U) (hg : 1 ≤ G) (hf : U*G^4 ≤ F) :
    1/duration U v ≤ directRate F v (G/v^2) := by
  have hg' := zero_lt_one.trans_le hg
  rw [duration,directRate]
  field_simp
  exact hf

variable [DecidableEq ι] {n : ℕ}

lemma Sample.radius (s : Sample hm A B U E v q u t) (hf : DirectCap hm E U G N F) :
    2*‖q t‖ ≤ F*v :=
  s.positions.trans (mul_le_mul_of_nonneg_right hf.positions s.positive.le)

lemma Sample.distance (s : Sample hm A B U E ((scale n)^2000) q u t)
    (hf : DirectCap hm E U G N F) (h : Large F (scale n)) (p : Fin 5 ≃ ι) :
    ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ (scale n)^3000 := by
  have hh (i : Fin 5) := norm_le_pi_norm (q t) (p i)
  apply le_trans _ ((s.radius hf).trans (h.scaled.trans (h.power (by decide))))
  rw [two_mul]
  exact norm_sub_le_of_le (hh 2) ((labelMasses M hm p).pair.center_norm (hh 0) (hh 1))

end

/-!
## A third particle in either of the remaining two groups
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open TruthMines.FiveBody.System

lemma two_proximity {m : Masses} {X : System} (hd : 0 ≤ D) (hx : ‖X.out.q t‖ ≤ D)
    {z : Space} (hz : z = X.third.q t ∨ z = X.left.q t ∨ z = X.right.q t)
    (hy : ‖z-(X.binary m).q t‖ ≤ D) :
    ∃ e : Arrangement, ‖(doubleOuter X m e t).2.1.1‖ ≤ 2*D := by
  rcases hz with rfl|hz
  · exact ⟨Equiv.refl _,hy.trans (by linarith)⟩
  let c := m.outer.center (X.left.q t) (X.right.q t)
  have he := pair_dist m.outer (X.left.q t) (X.right.q t)
  have hh : ‖c-z‖ ≤ D := by
    rw [norm_sub_rev]
    rcases hz with rfl|rfl
    · exact he.1.trans hx
    · exact he.2.trans hx
  refine ⟨Equiv.swap 1 2,?_⟩
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub c z ((X.binary m).q t)).trans (add_le_add hh hy)

lemma other_speed {m : Masses} {X : System} (hv : 0 < v) (hf : 2*U ≤ F)
    (hμ : m.outer.μ⁻¹ ≤ F)
    (hx : ‖(X.binary m).u t‖ ≤ U*v) (hy : ‖X.third.u t‖ ≤ U*v)
    (hz : ‖m.outer.center (X.left.u t) (X.right.u t)‖ ≤ U*v)
    {z : Space} (ha : z = X.third.u t ∨ z = X.left.u t ∨ z = X.right.u t) :
    ‖z-(X.binary m).u t‖ ≤ F*v*(1+‖secondMomentum X m t‖/v) := by
  let c := m.outer.center (X.left.u t) (X.right.u t)
  let P := ‖secondMomentum X m t‖
  have hp := m.outer.μ_pos
  have he : ‖X.right.u t-X.left.u t‖ ≤ F*P := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hμ (show 0 ≤ P from norm_nonneg _))
    change _ ≤ m.outer.μ⁻¹ * ‖m.outer.μ • (X.right.u t-X.left.u t)‖
    rw [norm_smul,Real.norm_of_nonneg hp.le,inv_mul_cancel_left₀ hp.ne']
  have hh : ‖z‖ ≤ F*P + U*v := by
    rcases ha with rfl|ha
    · exact hy.trans (le_add_of_nonneg_left ((norm_nonneg _).trans he))
    have hb := pair_dist m.outer (X.left.u t) (X.right.u t)
    refine (norm_le_norm_sub_add z c).trans (add_le_add ?_ hz)
    rcases ha with rfl|rfl
    · exact hb.1.trans he
    · exact hb.2.trans he
  refine (norm_sub_le_of_le hh hx).trans ?_
  rw [show F*v*(1+‖secondMomentum X m t‖/v) = F*v + F*P by unfold P; field_simp]
  linarith only [mul_le_mul_of_nonneg_right hf hv.le]

omit [Fintype ι] in
lemma remaining (p : Fin 5 ≃ ι) (hi : p 0 ≠ i) (hj : p 1 ≠ i) (x : Config ι) :
    x i = x (p 2) ∨ x i = x (p 3) ∨ x i = x (p 4) := by
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · contradiction
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end

/-!
## Charging both tests in the presence of a second binary

After reordering, the third particle in the work estimate need not be
the single particle in the double-binary coordinates.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

variable [DecidableEq ι] {n : ℕ}

namespace Sample

variable (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
include s h hn hf

lemma second_charge (ha : Primary p G ((scale n)^2000) (q t)) (hb : Second p ((scale n)^2000) (q t))
    (hi : p 0 ≠ i) (hj : p 1 ≠ i) (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖q t i-(massesAt hm (p 0) (p 1)).center (q t (p 0)) (q t (p 1))‖ ≤ D) :
    DirectCharge F ((scale n)^2000) D
      ‖u t i-(massesAt hm (p 0) (p 1)).center (u t (p 0)) (u t (p 1))‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let v := (scale n)^2000
  let X := labeled q u p
  let m := labelMasses M hm p
  have hv : 0 < v := s.positive
  have hp : 0 < D := lt_of_lt_of_le (by positivity) (show 1/v^2 ≤ D from hl)
  obtain ⟨hx,hx'⟩ := s.primary hn ha
  obtain ⟨hz,hz'⟩ := s.secondary hn hb
  obtain ⟨hc,ho,hμ,_⟩ := hf.labels p
  have hy : ‖X.third.u t‖ ≤ U*v := s.velocity.single s.guard _ hb.1
  obtain ⟨e,he⟩ := two_proximity (m := m) (X := X) (t := t) hp.le
    (hb.2.trans hl) (remaining p hi hj (q t)) hd
  have he' : ‖(doubleOuter X m e t).2.1.1‖ ≤ F*D :=
    he.trans (mul_le_mul_of_nonneg_right h.fixed hp.le)
  have hh : ∀ a, ‖(doubleCenters X m t a).2‖ ≤ U*v := by
    intro a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  have hout : OuterBound (doubleOuter X m e t) (F*D) (F*v) (F*v) :=
    outer_bound ho hv.le (labeled_positions hm p le_rfl .two) hh (s.radius hf) he'
  have hg := other_speed (m := m) (X := X) (t := t) hv hf.velocity hμ hx hy hz
    (remaining p hi hj (u t))
  apply direct_charge hv hp h.pos (le_add_of_nonneg_right (by positivity)) hg
  exact two_cost h (s.invariant hc) hl hu X rfl m rfl e hout
    (hx'.mono (div_le_div_of_nonneg_right hf.coefficient (sq_nonneg _))
      (div_le_div_of_nonneg_right hf.coefficient hv.le))
    ⟨hz'.positive,hz'.length.trans hf.coefficient,hz'.energy.trans hf.coefficient⟩

lemma single_or_paid (ha : Primary p G ((scale n)^2000) (q t))
    (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D) :
    (labeled q u p).Speeds (labelMasses M hm p) (U*(scale n)^2000) t ∨
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  rcases s.classify hn ha with hh|⟨f,h₀,h₁,hb⟩
  · exact Or.inl hh
  right
  have hp : Primary f G ((scale n)^2000) (q t) := by
    unfold Primary
    rw [h₀,h₁]
    exact ha
  have hi : f 0 ≠ p 2 := by rw [h₀]; exact p.injective.ne (by decide)
  have hj : f 1 ≠ p 2 := by rw [h₁]; exact p.injective.ne (by decide)
  have he := s.second_charge h hn hf hp hb hi hj hl hu
  rw [h₀,h₁] at he
  exact he hd

end Sample

end

/-!
## Immediate charge or an isolated interior state

A configuration outside the direct windows has both a small internal
distance and a large exterior clearance. The smaller distance threshold
applies when the messenger momentum is below the fast-pass cutoff.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

structure Residual (X : System) (m : Masses) (U k t : ℝ) : Prop where
  speeds : X.Speeds m (U*k^2000) t
  isolated : 4*k^800 < X.clearance₃ m t
  small : ‖(X.y m).q t‖ < 1/k^1996
  slow : 1+‖X.momentum m t‖ < k^1500 → ‖(X.y m).q t‖ < 1/k^3000

variable [DecidableEq ι] {n : ℕ}

namespace Sample

variable (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
include s h hn hf

lemma immediate {P W : ℝ} (ha : Primary p G ((scale n)^2000) (q t))
    (hs : (labeled q u p).Speeds (labelMasses M hm p) (U*(scale n)^2000) t)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D)
    (hw : ‖(labeled q u p).momentum (labelMasses M hm p) t‖ ≤ W)
    (hp : (labeled q u p).clearance₃ (labelMasses M hm p) t ≤ P)
    (hh : Direct F (scale n) D W P) :
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let v := (scale n)^2000
  let X := labeled q u p
  let m := labelMasses M hm p
  have hv : 0 < v := s.positive
  obtain ⟨e,he⟩ := near_edge X m t
  obtain ⟨hc,ho,_⟩ := hf.labels p
  have hout : OuterBound (outside X m e t) P (F*v) (F*v) :=
    outer_bound ho hv.le (triple_position hm p le_rfl) (center_speed hs.outer)
      (s.radius hf) (he.le.trans hp)
  have hy : ‖(X.y m).u t‖ ≤ F*v*1 := by
    rw [mul_one]
    exact (norm_sub_le_of_le hs.third hs.first).trans (by
      linarith only [mul_le_mul_of_nonneg_right hf.velocity hv.le])
  have hx := (s.primary hn ha).2
  have hx' : Core X m t (F/v^2) (F/v) := hx.mono
    (div_le_div_of_nonneg_right hf.coefficient (sq_nonneg _))
    (div_le_div_of_nonneg_right hf.coefficient hv.le)
  have hh' : 0 < D := lt_of_lt_of_le (by positivity) (show 1/v^2 ≤ D from hh.lower)
  apply direct_charge hv hh' h.pos le_rfl hy
  rw [mul_one]
  exact chart_cost h (s.invariant hc) e .direct _ _ rfl (hh.range h) hout hx'
    ⟨hd,hw⟩ trivial (by have := h.pos; have := h.kpos; unfold directRate; positivity) (hh.budget h)

lemma after_direct (ha : Primary p G ((scale n)^2000) (q t))
    (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D) :
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) ∨
    Residual (labeled q u p) (labelMasses M hm p) U (scale n) t := by
  let k := scale n
  let X := labeled q u p
  let m := labelMasses M hm p
  rcases s.single_or_paid h hn hf ha hl hu hd with hs|hp
  · have hv := s.positive
    have hm : ‖X.momentum m t‖ ≤ F*k^2000 := hs.messenger.trans (by
      have hh := (hn.relative p).trans hf.coefficient
      change 2*m.triple.μ*U ≤ F at hh
      change m.triple.μ * (2*(U*k^2000)) ≤ _
      linarith only [mul_le_mul_of_nonneg_right hh hv.le])
    have hs' : X.clearance₃ m t ≤ F*k^2000 :=
      (min_le_left _ _).trans ((positions_separation (le_refl ‖q t‖) (p 3) (p 4)).trans (s.radius hf))
    have hg : 1 ≤ F*k^2000 := one_le_mul_of_one_le_of_one_le h.one s.unit
    have hq : 1 ≤ F*k^800 := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base)
    have h₁ : F*k^800 ≤ F*k^2000 := mul_le_mul_of_nonneg_left (h.power (by decide)) h.pos.le
    by_cases hnear : X.clearance₃ m t ≤ 4*k^800
    · have hnear' := hnear.trans (mul_le_mul_of_nonneg_right hf.fixed (pow_nonneg h.kpos.le _))
      exact Or.inl (s.immediate h hn hf ha hs hd hm hnear'
        ⟨hl,hu,hg,le_rfl,hq,h₁,Or.inl le_rfl⟩)
    by_cases hfar : 1/k^1996 ≤ D
    · exact Or.inl (s.immediate h hn hf ha hs hd hm hs'
        ⟨hl,hu,hg,le_rfl,hg,le_rfl,Or.inr (Or.inl hfar)⟩)
    by_cases hm' : 1+‖X.momentum m t‖ < k^1500 ∧ 1/k^3000 ≤ D
    · have hw : ‖X.momentum m t‖ ≤ F*k^1500 :=
        ((le_add_of_nonneg_left zero_le_one).trans hm'.1.le).trans
          (le_mul_of_one_le_left (pow_nonneg h.kpos.le _) h.one)
      exact Or.inl (s.immediate h hn hf ha hs hd hw hs' ⟨hl,hu,
        one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base),
        mul_le_mul_of_nonneg_left (h.power (by decide)) h.pos.le,hg,le_rfl,
        Or.inr (Or.inr ⟨hm'.2,le_rfl⟩)⟩)
    exact Or.inr ⟨hs,lt_of_not_ge hnear,hd.trans_lt (lt_of_not_ge hfar),
      fun hb => hd.trans_lt (lt_of_not_ge fun hh => hm' ⟨hb,hh⟩)⟩
  · exact Or.inl hp

end Sample

end

/-!
## Size and spin after removing the direct cells
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

variable {X : System} {m : Masses}

lemma System.rotation_le (X : System) (m : Masses) (t : ℝ) :
    ‖X.rotation m t‖ ≤ ‖X.x.q t‖ * ‖X.innerMomentum m t‖ +
      ‖(X.y m).q t‖ * ‖X.momentum m t‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_spin_le _ _) (norm_spin_le _ _))

namespace Residual

variable (hr : Residual X m U k t) (h : Large F k) (hn : N ≤ F)
    (hx : Core X m t (N/(k^2000)^2) (N/k^2000))
include hr h hx

include hn in
lemma interior (hm : m.pair.μ + m.triple.μ ≤ F) : HitsInterior X m (k^800) t := by
  have hk := h.kpos
  have hb : ‖X.x.q t‖ ≤ 1/k := by
    refine hx.length.trans ?_
    have he := (h.power (by decide : 2 ≤ 2000*2))
    rw [div_le_div_iff₀ (by positivity) hk,one_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_right (hn.trans h.le) hk.le).trans ((sq k).symm.le.trans he)
  have hy : ‖(X.y m).q t‖ ≤ 1/k :=
    hr.small.le.trans (one_div_le_one_div_of_le hk (by simpa using h.power (by decide : 1 ≤ 1996)))
  refine ⟨le_of_sq_le_sq ?_ zero_le_one,hr.isolated⟩
  rw [System.square_size,System.sizeSq,one_pow]
  have ha := m.pair.μ_pos
  have hc := m.triple.μ_pos
  calc
    _ ≤ m.pair.μ*(1/k)^2 + m.triple.μ*(1/k)^2 := by gcongr
    _ = (m.pair.μ + m.triple.μ) / k^2 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (hm.trans (h.le.trans (by simpa using h.power (by decide : 1 ≤ 2))))

include hn in
lemma wide (hp : ‖X.momentum m t‖ ≤ N*k^2000) :
    ‖X.rotation m t‖ ≤ k^7/2 := by
  have hk := h.kpos
  have h₁ : N/k^2000 ≤ 1 := (div_le_one (by positivity)).mpr (hn.trans (h.at_least (by decide)))
  have h₂ : ‖(X.y m).q t‖*‖X.momentum m t‖ ≤ k^5 := by
    have hh := hr.small
    calc
      _ ≤ 1/k^1996 * (k*k^2000) := mul_le_mul hh.le
        (hp.trans (mul_le_mul_of_nonneg_right (hn.trans h.le) (by positivity))) (norm_nonneg _)
        (by positivity)
      _ = k^5 := by field_simp
  apply (X.rotation_le m t).trans
  have he : 4*k^5 ≤ k^7 := by
    rw [show k^7 = k^2*k^5 from pow_add k 2 5]
    exact mul_le_mul_of_nonneg_right ((show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h.two 2)) (by positivity)
  linarith only [hx.product,h₁,h₂,he,one_le_pow₀ (n := 5) h.base]

lemma slow_spin (hn' : 0 ≤ N) (hk' : N+1 ≤ K) (hw : 1+‖X.momentum m t‖ < k^1500) :
    ‖X.rotation m t‖ ≤ K/k^1500 := by
  have hk := h.kpos
  have he : ‖(X.y m).q t‖ * ‖X.momentum m t‖ ≤ 1/k^1500 := by
    have hp : ‖X.momentum m t‖ ≤ k^1500 := by linarith
    calc
      _ ≤ 1/k^3000 * k^1500 :=
        mul_le_mul (hr.slow hw).le hp (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  apply (X.rotation_le m t).trans
  refine (add_le_add (hx.product.trans (div_le_div_of_nonneg_left hn'
    (pow_pos hk 1500) (h.power (by decide)))) he).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right hk' (by positivity)

end Residual

end

/-!
## Coverage of the full corrected-work test
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

variable [DecidableEq ι] {n : ℕ}

namespace Sample

lemma hard_primary (s : Sample hm A B U E v q u t) (hg : A/2 ≤ G)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2)) :
    Primary p G v (q t) ∧ (labeled q u p).Closest (labelMasses M hm p) t := by
  let m := massesAt hm (p 0) (p 1)
  have hv := s.positive
  have ha := (s.param.large (p 0) (p 1)).2.1
  have hd := m.hard_bound hv he
  have hx : ‖q t (p 1)-q t (p 0)‖ ≤ (A/v^2)/2 :=
    (hd.trans (div_le_div_of_nonneg_right ha (sq_nonneg _))).trans_eq (div_right_comm _ _ _)
  have hh (i : ι) (h₀ : p 0 ≠ i) (h₁ : p 1 ≠ i) :
      1/v^2 ≤ ‖q t i-q t (p 0)‖ ∧ 1/v^2 ≤ ‖q t i-q t (p 1)‖ := by
    have hu := s.safe.exterior hv (p.injective.ne (by decide)) ha he ⟨i,h₀,h₁⟩
    have hp : 1/v^2 ≤ (A/v^2)/2 := by
      rw [div_right_comm A]
      exact div_le_div_of_nonneg_right (by linarith [s.param.size]) (sq_nonneg _)
    have ht := m.source_gap (q₁ := q t (p 0)) (q₂ := q t (p 1)) (P := q t i) hx hu
    exact ⟨hp.trans ht.1,hp.trans ht.2⟩
  refine ⟨⟨?_,hd.trans (div_le_div_of_nonneg_right (ha.trans hg) (sq_nonneg _))⟩,
    hard_closest hm p q u t hv s.safe ha he⟩
  rcases le_total ‖q t (p 1)-q t (p 0)‖ (1/v^2) with ha'|ha'
  · exact Or.inl ha'
  refine Or.inr ⟨fun i hi => ?_,fun i hi => ?_⟩
  · by_cases hj : p 1 = i
    · rwa [← hj]
    exact (hh i hi hj).1
  · by_cases hj : p 0 = i
    · rwa [← hj,norm_sub_rev]
    exact (hh i hj hi).2

lemma residual_data (s : Sample hm A B U E (k^2000) q u t)
    (h : Large F k) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (ha : Primary p G (k^2000) (q t))
    (hr : Residual (labeled q u p) (labelMasses M hm p) U k t) :
    let m := labelMasses M hm p
    let X := labeled q u p
    HitsInterior X m (k^800) t ∧ ‖X.rotation m t‖ ≤ k^7/2 ∧
    ‖X.momentum m t‖ ≤ N*k^2000 := by
  have hx := (s.primary hn ha).2
  have hp := hr.speeds.messenger.trans (show
      (labelMasses M hm p).triple.μ * (2*(U*k^2000)) ≤ N*k^2000 by
    linarith only [mul_le_mul_of_nonneg_right (hn.relative p) s.positive.le])
  exact ⟨hr.interior h hf.coefficient hx (hf.labels p).2.2.2,hr.wide h hf.coefficient hx hp,hp⟩

theorem hard_covered (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (hg : A/2 ≤ G) (hk : N+1 ≤ K) (C : ℝ)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(((scale n)^2000)^2/2)) :
    Covered hm p q u ((scale n)^800) C K ((scale n)^1500) ((scale n)^7) ((scale n)^2000) t
      (ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) ((scale n)^2000) (q t) (u t)))
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  obtain ⟨ha,hc⟩ := s.hard_primary hg he
  rcases s.after_direct h hn hf ha (s.minimum hc) (s.distance hf h p) le_rfl with hh|hr
  · exact Or.inl hh.2
  obtain ⟨hi,hl,_⟩ := s.residual_data h hn hf ha hr
  refine Or.inr ⟨⟨hi,hl,?_⟩,Or.inr ⟨hc,le_rfl⟩⟩
  intro r hs hw
  rw [hs.2.1 hc] at hw
  exact hr.slow_spin h (s.primary hn ha).2 (zero_le_one.trans (hn.base.trans hn.ceiling)) hk hw

end Sample

end

/-!
## Choosing a primary pair near a triple test

If the closest pair does not form an admissible group, one of its
members is matched to an outsider. Use that match and retain the other
endpoint. The remaining member witnesses a nearby exterior center.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open TruthMines.FiveBody.System

omit [Fintype ι] in
lemma triple_offset (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (hx : ‖q t (p 1)-q t (p 0)‖ ≤ D/2) (hy : ‖q t (p 2)-q t (p 0)‖ ≤ D/2) :
    ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D := by
  let m := (labelMasses M hm p).pair
  exact (norm_sub_le_norm_sub_add_norm_sub (q t (p 2)) (q t (p 0))
    (m.center (q t (p 0)) (q t (p 1)))).trans
      ((add_le_add hy ((pair_dist m _ _).1.trans hx)).trans_eq (add_halves _))

omit [Fintype ι] in
lemma fourth_center (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (h₀ : p 0 ≠ i) (h₁ : p 1 ≠ i) (h₂ : p 2 ≠ i)
    (hx : ‖q t (p 1)-q t (p 0)‖ ≤ D/2) (hy : ‖q t (p 2)-q t (p 0)‖ ≤ D/2)
    (hz : ‖q t i-q t (p 0)‖ ≤ D/2) :
    (labeled q u p).clearance₃ (labelMasses M hm p) t ≤ 2*D := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hh : ‖q t i-(X.binary m).q t‖ ≤ D :=
    (norm_sub_le_norm_sub_add_norm_sub _ (q t (p 0)) _).trans
      ((add_le_add hz ((pair_dist m.pair _ _).1.trans hx)).trans_eq (add_halves _))
  have hg : ‖(X.binary m).q t-(X.cluster m).q t‖ ≤ D :=
    (pair_dist m.triple _ _).1.trans (triple_offset hm p q u t hx hy)
  have he : ‖q t i-(X.cluster m).q t‖ ≤ 2*D :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hh hg).trans_eq (two_mul _).symm)
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · contradiction
  · contradiction
  · contradiction
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans he)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans he)

def Crossed (hm : ∀ i, 0 < M i) (G v : ℝ) (q u : ℝ → Config ι) (t : ℝ) :=
  ∃ f : Fin 5 ≃ ι, Primary f G v (q t) ∧
    ‖((labeled q u f).y (labelMasses M hm f)).q t‖ ≤ G/v^2 ∧
    (labeled q u f).clearance₃ (labelMasses M hm f) t ≤ 2*(G/v^2)

omit [Fintype ι] in
lemma crossed_of_partner (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (hg : 2 ≤ G)
    {a b : ι} (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (hib : i ≠ b) (hjb : j ≠ b) (hab : a ≠ b)
    (hx : ‖q t j-q t i‖ < 1/v^2) (hy : ‖q t a-q t i‖ ≤ G/v^2/2)
    (hz : ‖q t b-q t i‖ ≤ G/v^2/2) :
    Crossed hm G v q u t := by
  obtain ⟨f,rfl,rfl,rfl⟩ := order_triple p hij hia hja
  have hh : 1/v^2 ≤ G/v^2/2 := by
    rw [div_right_comm G]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have he := hx.le.trans hh
  exact ⟨f,⟨Or.inl hx.le,he.trans (half_le_self (by linarith [norm_nonneg (q t (f 1)-q t (f 0))]))⟩,
    triple_offset hm f q u t he hy,fourth_center hm f q u t hib hjb hab he hy hz⟩

end

/-!
## Exhaustion of the configurations of a small triple
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

omit [Fintype ι] in
lemma canonical_small (p : Fin 5 ≃ ι) {x : Config ι} (r : Fin 3 ≃ Fin 3) (hr : canonical r)
    (hd : diameter x (p 0) (p 1) (p 2) ≤ D) :
    diameter x (reorder p r 0) (reorder p r 1) (reorder p r 2) ≤ D := by
  simp only [diameter,max_le_iff] at hd ⊢
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hd
  rcases hr with rfl|rfl|rfl
  · exact ⟨⟨h₁,h₂⟩,h₃⟩
  · exact ⟨⟨h₂,h₁⟩,(norm_sub_rev (x (p 1)) (x (p 2))).le.trans h₃⟩
  · exact ⟨⟨(norm_sub_rev (x (p 1)) (x (p 2))).le.trans h₃,
      (norm_sub_rev (x (p 0)) (x (p 2))).le.trans h₂⟩,
      (norm_sub_rev (x (p 0)) (x (p 1))).le.trans h₁⟩

omit [Fintype ι] in
lemma primary_or_crossed (hg : 2 ≤ G)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ G/v^2/2) :
    Crossed hm G v q u t ∨
    (Primary p G v (q t) ∧ ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ G/v^2) := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show
    (‖q t (p 1)-q t (p 0)‖ ≤ G/v^2/2 ∧ ‖q t (p 2)-q t (p 0)‖ ≤ G/v^2/2) ∧
    ‖q t (p 2)-q t (p 1)‖ ≤ G/v^2/2 by simpa only [diameter,max_le_iff] using hd)
  by_cases hh : Matched v (q t) (p 0) (p 1)
  · exact Or.inr ⟨⟨hh,h₁.trans (half_le_self (div_nonneg (by linarith) (sq_nonneg _)))⟩,
      triple_offset hm p q u t h₁ h₂⟩
  left
  have he : 1/v^2 < ‖q t (p 1)-q t (p 0)‖ := lt_of_not_ge fun h => hh (Or.inl h)
  have he₁ : 1/v^2 < ‖q t (p 2)-q t (p 0)‖ := he.trans_le (System.closest_iff.mp hc).1
  have he₂ : 1/v^2 < ‖q t (p 2)-q t (p 1)‖ := he.trans_le (System.closest_iff.mp hc).2
  have h₀₁ := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  have h₀₂ := p.injective.ne (by decide : (0:Fin 5) ≠ 2)
  have h₁₂ := p.injective.ne (by decide : (1:Fin 5) ≠ 2)
  have hn : ¬ (Alone (1/v^2) (q t) (p 0) ∧ Alone (1/v^2) (q t) (p 1)) :=
    fun h => hh (Or.inr h)
  rcases not_and_or.mp hn with h|h
  · unfold Alone at h
    push Not at h
    obtain ⟨j,hj,hx⟩ := h
    have hj₁ : j ≠ p 1 := by rintro rfl; exact hx.not_ge he.le
    have hj₂ : j ≠ p 2 := by rintro rfl; exact hx.not_ge he₁.le
    exact crossed_of_partner hm p hg hj h₀₁ hj₁ h₀₂ hj₂ h₁₂ hx h₁ h₂
  · unfold Alone at h
    push Not at h
    obtain ⟨j,hj,hx⟩ := h
    rw [norm_sub_rev] at he h₁
    have hj₀ : j ≠ p 0 := by rintro rfl; exact hx.not_ge he.le
    have hj₂ : j ≠ p 2 := by rintro rfl; exact hx.not_ge he₂.le
    exact crossed_of_partner hm p hg hj h₀₁.symm hj₀ h₁₂ hj₂ h₀₂ hx h₁ h₃

omit [Fintype ι] in
theorem triple_choice (hm : ∀ i, 0 < M i) (hg : 2 ≤ G)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ G/v^2/2) :
    Crossed hm G v q u t ∨ ∃ r : Fin 3 ≃ Fin 3,
      Primary (reorder p r) G v (q t) ∧
      ‖((labeled q u (reorder p r)).y (labelMasses M hm (reorder p r))).q t‖ ≤ G/v^2 := by
  obtain ⟨r,hc,_,hr⟩ := choose_closest hm p q u t
  exact (primary_or_crossed hg hc (canonical_small p r hr hd)).imp_right fun hh => ⟨r,hh⟩

end

/-!
## Coverage of the entire triple-stop test

In the residual case the spin bound suppresses all fast charges.
Reordering the three labels does not change this bound.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

lemma triple_spin_small {X : System} {m : Masses}
    (hv : 0 < v) (hx : Core X m t (N/v^2) (N/v))
    (hy : ‖(X.y m).q t‖ ≤ G/v^2) (hp : ‖X.momentum m t‖ ≤ N*v) :
    ‖X.rotation m t‖ ≤ (N+G*N)/v := by
  refine (X.rotation_le m t).trans ((add_le_add hx.product
    (mul_le_mul hy hp (norm_nonneg _) ((norm_nonneg _).trans hy))).trans_eq ?_)
  field_simp

omit [Fintype ι] in
lemma triple_residual {r : Fin 3 ≃ Fin 3}
    (h : Large F k) (hc : 0 < C) (hK : N+G*N ≤ K) (hK' : 4*C*(N+G*N) ≤ K)
    (hi : let m := labelMasses M hm (reorder p r)
          let X := labeled q u (reorder p r)
          HitsInterior X m (k^800) t ∧ ‖X.rotation m t‖ ≤ k^7/2 ∧
          ‖X.rotation m t‖ ≤ (N+G*N)/k^2000) (a g : ENNReal) :
    Covered hm p q u (k^800) C K (k^1500) (k^7) (k^2000) t a g := by
  dsimp only [HitsInterior] at hi
  rw [re_size,re_gap,re_rotation] at hi
  obtain ⟨hl,hu,hs⟩ := hi
  have hk := h.kpos
  have hv := pow_pos hk 2000
  have he := (le_div_iff₀ hv).mp hs
  have hn := (mul_nonneg (norm_nonneg _) hv.le).trans he
  refine Or.inr ⟨⟨hl,hu,fun _ _ _ => ?_⟩,Or.inl ?_⟩
  · exact hs.trans ((div_le_div_of_nonneg_left hn (pow_pos hk 1500)
      (h.power (by decide))).trans (div_le_div_of_nonneg_right hK (by positivity)))
  · linarith only [mul_le_mul_of_nonneg_left he hc.le,hK']

lemma triple_size (hg : 2*(2*A+6) ≤ G) (v : ℝ) : enlarged A v ≤ G/v^2/2 := by
  rw [enlarged,← mul_div_assoc,← add_div,div_right_comm G]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

variable [DecidableEq ι] {n : ℕ}

theorem Sample.triple_covered (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (hg : 2*(2*A+6) ≤ G) (hc : 0 < C) (hK : N+G*N ≤ K) (hK' : 4*C*(N+G*N) ≤ K)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ enlarged A ((scale n)^2000)) :
    Covered hm p q u ((scale n)^800) C K ((scale n)^1500) ((scale n)^7) ((scale n)^2000) t
      (ENNReal.ofReal (1/duration U ((scale n)^2000))) (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let k := scale n
  let v := k^2000
  have hv := s.positive
  have hg' : 2 ≤ G := by linarith [s.param.size]
  have hl : 1/v^2 ≤ G/v^2 := div_le_div_of_nonneg_right hn.base (sq_nonneg _)
  have he : G/v^2 ≤ F := (div_le_self (zero_le_one.trans hn.base)
    (one_le_pow₀ s.unit)).trans (hn.ceiling.trans hf.coefficient)
  have hu := he.trans (h.at_least (by decide : 1 ≤ 3000))
  have hh := ENNReal.ofReal_le_ofReal (direct_time hv s.param.speed hn.base hf.triple)
  rcases triple_choice (u := u) hm hg' (hd.trans (triple_size hg _)) with
    ⟨f,ha,hy,hs⟩|⟨r,ha,hy⟩
  · rcases s.after_direct h hn hf ha hl hu hy with hp|hr
    · exact Or.inl (hh.trans hp.1)
    · have hq := he.trans (h.at_least (by decide : 1 ≤ 800))
      have hu' := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)
      exact (hr.isolated.not_ge (hs.trans (hu'.trans (mul_le_mul_of_nonneg_right
        (by norm_num) (pow_nonneg h.kpos.le _))))).elim
  · rcases s.after_direct h hn hf ha hl hu hy with hp|hr
    · exact Or.inl (hh.trans hp.1)
    · obtain ⟨hi,hl',hw⟩ := s.residual_data h hn hf ha hr
      exact triple_residual (r := r) h hc hK hK'
        ⟨hi,hl',triple_spin_small hv (s.primary hn ha).2 hy hw⟩ _ _

end

/-!
## Choosing the impact and spin constants before the speed scale
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open Real

structure ImpactCap (hm : ∀ i, 0 < M i) (E G N K : ℝ) : Prop where
  fixed : 4 ≤ K
  small : N+1 ≤ K
  triple : N+G*N ≤ K
  exclude : 4*N*(N+G*N) ≤ K
  energy : ∀ p, 128*momentumLimit hm p E ≤ K
  impulse : ∀ p, let m := labelMasses M hm p
    128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem impact_cap_eventually (hm : ∀ i, 0 < M i) (E G N : ℝ) :
    ∀ᶠ K in atTop, ImpactCap hm E G N K := by
  have he : ∀ᶠ K in atTop, ∀ p, 128*momentumLimit hm p E ≤ K :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hi : ∀ᶠ K in atTop, ∀ p, let m := labelMasses M hm p
      128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K := by
    refine eventually_all.mpr fun p => ?_
    let m := labelMasses M hm p
    filter_upwards [eventually_ge_atTop (m.triple.μ * (128*π*(8*m.triple.μ*m.total)))] with K hk
    exact (le_inv_mul_iff₀ m.triple.μ_pos).mpr hk
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (N+1),
    eventually_ge_atTop (N+G*N),eventually_ge_atTop (4*N*(N+G*N)),he,hi]
    with K h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

omit [DecidableEq ι] in
lemma MatchedCap.positive (hn : MatchedCap hm B U G N) : 0 < N :=
  zero_lt_one.trans_le (hn.base.trans hn.ceiling)

lemma impact_data (hp : Parameters hm A B U) (E : ℝ) :
    ∃ G N K F, 2*(2*A+6) ≤ G ∧ A/2 ≤ G ∧ MatchedCap hm B U G N ∧
      ImpactCap hm E G N K ∧ DirectCap hm E U G N F ∧ ∀ p, SlabCap hm p E U K F := by
  let G := 2*(2*A+6)
  have hg : 1 ≤ G := by unfold G; linarith [hp.size]
  obtain ⟨N,hn⟩ := (matched_cap_eventually hm B U hg).exists
  obtain ⟨K,hk⟩ := (impact_cap_eventually hm E G N).exists
  have hs : ∀ᶠ F in atTop, ∀ p, SlabCap hm p E U K F :=
    eventually_all.mpr fun p => slab_cap_eventually hm p E U K
  obtain ⟨F,hf,hs'⟩ := ((direct_cap_eventually hm E U G N).and hs).exists
  exact ⟨G,N,K,F,le_rfl,by unfold G; linarith [hp.size],hn,hk,hf,hs'⟩

end

/-!
## Verifying the visit hypotheses for all sufficiently large scales
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

lemma visit_path (m : Masses) (U : ℝ) :
    ∀ᶠ k : ℝ in atTop,
      2*(U*k^2000)*(4*m.extent/(m.triple.μ⁻¹*(k^1500/2))) ≤ 3*k^800 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (16*U*m.extent*m.triple.μ)] with k hk he
  have hp := zero_lt_one.trans_le hk
  calc
    _ = 16*U*m.extent*m.triple.μ * k^500 := by
      have := m.triple.μ_pos
      field_simp
      ring
    _ ≤ k * k^500 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = k^501 := (pow_succ' _ _).symm
    _ ≤ k^800 := pow_le_pow_right₀ hk (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

lemma visit_error (m : Masses) (E N : ℝ) (hk' : 4 ≤ K) :
    ∀ᶠ k : ℝ in atTop, let e := E*(88*m.outer.total/(k^800)^3)
                       e*(N*k^2000) ≤ 1 ∧ e ≤ K/k^1500 ∧ e ≤ k^7/2 := by
  let a := E*(88*m.outer.total)
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (a*N),
    eventually_ge_atTop a] with k hk he ha
  have h₁ : 1 ≤ k := by linarith
  have hp : 0 < k := by linarith
  have hh : E*(88*m.outer.total/(k^800)^3) = a/k^2400 := by
    unfold a
    rw [← mul_div_assoc,← pow_mul]
  have hb (m : ℕ) (hm : 1 ≤ m) : k ≤ k^m := by
    simpa using pow_le_pow_right₀ h₁ hm
  dsimp only
  rw [hh]
  refine ⟨?_,?_,?_⟩
  · rw [show a/k^2400*(N*k^2000) = a*N/k^400 by field_simp]
    exact (div_le_one (by positivity)).mpr (he.trans (hb _ (by decide)))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ k*k^1500 := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = k^1501 := (pow_succ' _ _).symm
      _ ≤ k^2400 := pow_le_pow_right₀ h₁ (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · exact ((div_le_one (by positivity)).mpr (ha.trans (hb _ (by decide)))).trans
      (by linarith only [hk,hb 7 (by decide)])

theorem visit_scale [DecidableEq ι] (hp : Parameters hm A B U) (hn : MatchedCap hm B U G N)
    (hi : ImpactCap hm E G N K) :
    ∀ᶠ k : ℝ in atTop, VisitConstants hm E (k^2000) U (k^800) N K (k^1500) (k^7) := by
  have hd : ∀ᶠ k : ℝ in atTop, ∀ p, 4*(labelMasses M hm p).extent ≤ k :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have ht := eventually_all.mpr fun p => visit_path (labelMasses M hm p) U
  have he := eventually_all.mpr fun p => visit_error (labelMasses M hm p) E N hi.fixed
  filter_upwards [eventually_ge_atTop (4:ℝ),hd,ht,he] with k hk hd' ht' he'
  have h₁ : 1 ≤ k := by linarith
  have hp' : 0 < k := by linarith
  have hb (m : ℕ) (hm : 1 ≤ m) : k ≤ k^m := by
    simpa using pow_le_pow_right₀ h₁ hm
  refine ⟨by positivity,hp.speed,hn.positive,hk.trans (hb _ (by decide)),hi.fixed,?_,
    fun p => (hd' p).trans (hb _ (by decide)),hn.relative,hi.energy,hi.impulse,ht',he'⟩
  have hh : 1/(k^2000)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (one_le_pow₀ h₁))
  linarith only [hh,hk,hb 800 (by decide)]

end

end TruthMines.FiveBody
