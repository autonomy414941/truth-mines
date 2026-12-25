module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfacePaths

/-!
# Dyadic cycles in a flat hexagonal quotient

These templates check the finite part of the all-hexagon torus argument. The
projection interface records adjacency and the equality criterion for lattice
translations. It does not assume that an arbitrary hexagon cellulation has
already been developed into the lattice.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

@[ext]
structure HexPoint where
  color : Bool
  xy : ℤ × ℤ
  deriving DecidableEq

def hexA (x y : ℤ) : HexPoint := ⟨false, (x, y)⟩
def hexB (x y : ℤ) : HexPoint := ⟨true, (x, y)⟩

abbrev HexOffset (p : ℤ × ℤ) : Prop := p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1)

abbrev HexAdjacent (p q : HexPoint) : Prop :=
  (p.color = false ∧ q.color = true ∧ HexOffset (q.xy - p.xy)) ∨
  (q.color = false ∧ p.color = true ∧ HexOffset (p.xy - q.xy))

def hexNorm (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

/-- A projection of the honeycomb with pure translation identifications. -/
structure HexProjection {V : Type*} (G : SimpleGraph V) where
  point : HexPoint → V
  periods : Set (ℤ × ℤ)
  point_eq_iff : ∀ p q, point p = point q ↔ p.color = q.color ∧ q.xy - p.xy ∈ periods
  adj : ∀ p q, HexAdjacent p q → G.Adj (point p) (point q)

def cycleStepBool {n : ℕ} [NeZero n] (a b : Fin n) : Bool := decide (b = a + 1)

private theorem projection_inj_of_gap {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (template : Fin n → HexPoint)
    (hinj : Function.Injective template) (cutoff : ℕ)
    (hlocal : ∀ a b, (template a).color = (template b).color →
      hexNorm ((template b).xy - (template a).xy) < cutoff)
    (hgap : ∀ z ∈ Q.periods, z ≠ 0 → cutoff ≤ hexNorm z) :
    Function.Injective (Q.point ∘ template) := by
  intro a b hab
  obtain ⟨hcolor, hd⟩ := (Q.point_eq_iff _ _).mp hab
  have hzero : (template b).xy - (template a).xy = 0 := by
    by_contra hn
    exact (not_le_of_gt (hlocal a b hcolor)) (hgap _ hd hn)
  exact hinj (HexPoint.ext hcolor (sub_eq_zero.mp hzero).symm)

private theorem cycle_of_step_template {n : ℕ} [NeZero n] {V : Type*} {G : SimpleGraph V}
    (f : Fin n → V) (last : Fin n) (hinj : Function.Injective f)
    (hstep : ∀ i : Fin n, G.Adj (f i) (f (i + 1)))
    (hpath : CheckedPath cycleStepBool 0 last (List.finRange n))
    (hclose : cycleStepBool last 0 = true) (hn : 3 ≤ n) : HasCycleLength G n := by
  have hEdges : ∀ a b, cycleStepBool a b = true → G.Adj (f a) (f b) := by
    intro a b h
    have hab : b = a + 1 := of_decide_eq_true h
    rw [hab]
    exact hstep a
  simpa using checkedPath_close_edge f (fun _ _ _ _ h => hinj h) hEdges hpath hclose
    (by simpa using hn)

private theorem map_step_at_period_end {n : ℕ} [NeZero n] {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (raw representative : Fin n → HexPoint) (last : Fin n)
    (ending : HexPoint) (hpoint : ∀ i, Q.point (raw i) = Q.point (representative i))
    (hending : Q.point ending = Q.point (raw (last + 1)))
    (hsteps : ∀ i : Fin n, HexAdjacent (raw i) (if i = last then ending else raw (i + 1))) :
    ∀ i : Fin n, G.Adj (Q.point (representative i)) (Q.point (representative (i + 1))) := by
  intro i
  rw [← hpoint i, ← hpoint (i + 1)]
  by_cases hi : i = last
  · subst i
    have h : HexAdjacent (raw last) ending := by simpa using hsteps last
    rw [← hending]
    exact Q.adj _ _ h
  · exact Q.adj _ _ (by simpa [hi] using hsteps i)

private theorem natAbs_lt_of_interval {k : ℤ} {n : ℕ}
    (hl : -(n : ℤ) < k) (hr : k < n) : k.natAbs < n := by
  cases k with
  | ofNat k => simpa using hr
  | negSucc k =>
    change -(n : ℤ) < -((k : ℤ) + 1) at hl
    change k + 1 < n
    omega

private theorem hexNorm_lt_of_intervals {p : ℤ × ℤ} {n : ℕ}
    (hx : -(n : ℤ) < p.1 ∧ p.1 < n) (hy : -(n : ℤ) < p.2 ∧ p.2 < n)
    (hs : -(n : ℤ) < p.1 + p.2 ∧ p.1 + p.2 < n) : hexNorm p < n := by
  rw [hexNorm, max_lt_iff, max_lt_iff]
  exact ⟨natAbs_lt_of_interval hx.1 hx.2, natAbs_lt_of_interval hy.1 hy.2,
    natAbs_lt_of_interval hs.1 hs.2⟩

private theorem hexNorm_sub_lt_of_boxes {a b : HexPoint} {x y s : ℤ} {n : ℕ}
    (hax : x ≤ a.xy.1 ∧ a.xy.1 < x + n) (hbx : x ≤ b.xy.1 ∧ b.xy.1 < x + n)
    (hay : y ≤ a.xy.2 ∧ a.xy.2 < y + n) (hby : y ≤ b.xy.2 ∧ b.xy.2 < y + n)
    (has : s ≤ a.xy.1 + a.xy.2 ∧ a.xy.1 + a.xy.2 < s + n)
    (hbs : s ≤ b.xy.1 + b.xy.2 ∧ b.xy.1 + b.xy.2 < s + n) :
    hexNorm (b.xy - a.xy) < n := by
  apply hexNorm_lt_of_intervals <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

def hexSixteenTemplate : Fin 16 → HexPoint :=
  fun i => match i.val with
  | 0 => hexA 0 0
  | 1 => hexB 0 0
  | 2 => hexA (-1) 0
  | 3 => hexB (-1) 0
  | 4 => hexA (-2) 0
  | 5 => hexB (-2) 0
  | 6 => hexA (-3) 0
  | 7 => hexB (-3) 1
  | 8 => hexA (-3) 1
  | 9 => hexB (-2) 1
  | 10 => hexA (-2) 1
  | 11 => hexB (-2) 2
  | 12 => hexA (-2) 2
  | 13 => hexB (-1) 2
  | 14 => hexA (-1) 1
  | _ => hexB 0 1

theorem hex_sixteen_template_injective :
    Function.Injective hexSixteenTemplate := by
  exact List.nodup_ofFn.mp (by decide)

theorem hex_sixteen_template_step (i : Fin 16) :
    HexAdjacent (hexSixteenTemplate i) (hexSixteenTemplate (i + 1)) := by
  fin_cases i <;> decide

private def sixteenSumLow (p : HexPoint) : ℤ := if p.color then -2 else -3

private theorem sixteen_box (i : Fin 16) :
    let p := hexSixteenTemplate i
    (-3 ≤ p.xy.1 ∧ p.xy.1 < -3 + (4 : ℤ)) ∧ (0 ≤ p.xy.2 ∧ p.xy.2 < 0 + (4 : ℤ)) ∧
      (sixteenSumLow p ≤ p.xy.1 + p.xy.2 ∧ p.xy.1 + p.xy.2 < sixteenSumLow p + (4 : ℤ)) := by
  fin_cases i <;> decide

theorem hex_sixteen_template_small (i j : Fin 16) :
    (hexSixteenTemplate i).color = (hexSixteenTemplate j).color →
      hexNorm ((hexSixteenTemplate j).xy - (hexSixteenTemplate i).xy) < 4 := by
  intro hc
  have hs : sixteenSumLow (hexSixteenTemplate i) = sixteenSumLow (hexSixteenTemplate j) :=
    congrArg (fun c : Bool => if c then (-2 : ℤ) else -3) hc
  obtain ⟨hix, hiy, his⟩ := sixteen_box i
  obtain ⟨hjx, hjy, hjs⟩ := sixteen_box j
  rw [← hs] at hjs
  exact hexNorm_sub_lt_of_boxes (n := 4) hix hjx hiy hjy his hjs

theorem hex_projection_has_C16_of_large_periods {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (hgap : ∀ z ∈ Q.periods, z ≠ 0 → 4 ≤ hexNorm z) :
    HasCycleLength G 16 := by
  have hinj := projection_inj_of_gap Q hexSixteenTemplate hex_sixteen_template_injective
    4 hex_sixteen_template_small hgap
  apply cycle_of_step_template (Q.point ∘ hexSixteenTemplate) 15 hinj
  · exact fun i => Q.adj _ _ (hex_sixteen_template_step i)
  · decide
  · decide
  · decide

private theorem point_period_eq_zero {V : Type*} {G : SimpleGraph V} (Q : HexProjection G)
    (color : Bool) {z : ℤ × ℤ} (hz : z ∈ Q.periods) :
    Q.point ⟨color, z⟩ = Q.point ⟨color, 0⟩ := by
  symm
  apply (Q.point_eq_iff _ _).2
  exact ⟨rfl, by simpa using hz⟩

def normTwoPeriod (diagonal : Bool) : ℤ × ℤ := if diagonal then (1, 1) else (2, 0)

def hexFourRep (i : Fin 4) : HexPoint :=
  match i.val with
  | 0 => hexA 0 0
  | 1 => hexB 1 0
  | 2 => hexA 1 0
  | _ => hexB 0 0

def hexFourRaw (diagonal : Bool) (i : Fin 4) : HexPoint :=
  if i = 3 then ⟨true, normTwoPeriod diagonal⟩ else hexFourRep i

private theorem four_box (i : Fin 4) :
    let p := hexFourRep i
    (0 ≤ p.xy.1 ∧ p.xy.1 < 0 + (2 : ℤ)) ∧ (0 ≤ p.xy.2 ∧ p.xy.2 < 0 + (2 : ℤ)) ∧
      (0 ≤ p.xy.1 + p.xy.2 ∧ p.xy.1 + p.xy.2 < 0 + (2 : ℤ)) := by
  fin_cases i <;> decide

private theorem hex_four_raw_same_projection {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (diagonal : Bool) (hperiod : normTwoPeriod diagonal ∈ Q.periods)
    (i : Fin 4) : Q.point (hexFourRaw diagonal i) = Q.point (hexFourRep i) := by
  by_cases hi : i = 3
  · subst i
    exact point_period_eq_zero Q true hperiod
  · simp [hexFourRaw, hi]

private theorem hex_four_raw_steps (diagonal : Bool) (i : Fin 4) : HexAdjacent (hexFourRaw diagonal i)
    (if i = 3 then ⟨false, normTwoPeriod diagonal⟩ else hexFourRaw diagonal (i + 1)) := by
  cases diagonal <;> fin_cases i <;> decide

private theorem hex_four_rep_inj : Function.Injective hexFourRep :=
  List.nodup_ofFn.mp (by decide)

private theorem hex_four_cyclic_path : CheckedPath cycleStepBool (0 : Fin 4) 3 (List.finRange 4) := by
  decide

theorem hex_projection_has_C4_of_norm_two_normal_form {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (diagonal : Bool) (hperiod : normTwoPeriod diagonal ∈ Q.periods)
    (hgap : ∀ z ∈ Q.periods, z ≠ 0 → 2 ≤ hexNorm z) : HasCycleLength G 4 := by
  have hinj := projection_inj_of_gap Q hexFourRep
    hex_four_rep_inj 2 (by
      intro a b _
      obtain ⟨hax, hay, has⟩ := four_box a
      obtain ⟨hbx, hby, hbs⟩ := four_box b
      exact hexNorm_sub_lt_of_boxes (n := 2) hax hbx hay hby has hbs) hgap
  exact cycle_of_step_template (Q.point ∘ hexFourRep) 3 hinj
    (map_step_at_period_end Q _ _ _ _ (hex_four_raw_same_projection Q diagonal hperiod)
      (point_period_eq_zero Q false hperiod) (hex_four_raw_steps diagonal))
    hex_four_cyclic_path (by decide) (by decide)

def normThreePeriod (skew : Bool) : ℤ × ℤ := if skew then (2, 1) else (3, 0)

def hexEightRep (i : Fin 8) : HexPoint :=
  match i.val with
  | 0 => hexA 0 0
  | 1 => hexB 0 1
  | 2 => hexA 0 1
  | 3 => hexB 1 1
  | 4 => hexA 1 0
  | 5 => hexB 2 0
  | 6 => hexA 2 0
  | _ => hexB 0 0

def hexEightRaw (skew : Bool) (i : Fin 8) : HexPoint :=
  if i = 7 then ⟨true, normThreePeriod skew⟩ else hexEightRep i

private theorem eight_box (i : Fin 8) :
    let p := hexEightRep i
    (0 ≤ p.xy.1 ∧ p.xy.1 < 0 + (3 : ℤ)) ∧ (0 ≤ p.xy.2 ∧ p.xy.2 < 0 + (3 : ℤ)) ∧
      (0 ≤ p.xy.1 + p.xy.2 ∧ p.xy.1 + p.xy.2 < 0 + (3 : ℤ)) := by
  fin_cases i <;> decide

private theorem hex_eight_raw_same_projection {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (skew : Bool) (hperiod : normThreePeriod skew ∈ Q.periods)
    (i : Fin 8) : Q.point (hexEightRaw skew i) = Q.point (hexEightRep i) := by
  by_cases hi : i = 7
  · subst i
    exact point_period_eq_zero Q true hperiod
  · simp [hexEightRaw, hi]

private theorem hex_eight_raw_steps (skew : Bool) (i : Fin 8) : HexAdjacent (hexEightRaw skew i)
    (if i = 7 then ⟨false, normThreePeriod skew⟩ else hexEightRaw skew (i + 1)) := by
  cases skew <;> fin_cases i <;> decide

private theorem hex_eight_rep_inj : Function.Injective hexEightRep :=
  List.nodup_ofFn.mp (by decide)

private theorem hex_eight_cyclic_path : CheckedPath cycleStepBool (0 : Fin 8) 7 (List.finRange 8) := by
  decide

theorem hex_projection_has_C8_of_norm_three_normal_form {V : Type*} {G : SimpleGraph V}
    (Q : HexProjection G) (skew : Bool) (hperiod : normThreePeriod skew ∈ Q.periods)
    (hgap : ∀ z ∈ Q.periods, z ≠ 0 → 3 ≤ hexNorm z) : HasCycleLength G 8 := by
  have hinj := projection_inj_of_gap Q hexEightRep
    hex_eight_rep_inj 3 (by
      intro a b _
      obtain ⟨hax, hay, has⟩ := eight_box a
      obtain ⟨hbx, hby, hbs⟩ := eight_box b
      exact hexNorm_sub_lt_of_boxes (n := 3) hax hbx hay hby has hbs) hgap
  exact cycle_of_step_template (Q.point ∘ hexEightRep) 7 hinj
    (map_step_at_period_end Q _ _ _ _ (hex_eight_raw_same_projection Q skew hperiod)
      (point_period_eq_zero Q false hperiod) (hex_eight_raw_steps skew))
    hex_eight_cyclic_path (by decide) (by decide)

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
