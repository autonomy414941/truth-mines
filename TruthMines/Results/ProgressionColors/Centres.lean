/-
Adapted from Danil Pokulevskii, E160Upper/Centres.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.CentreMeasure
public import TruthMines.Results.ProgressionColors.CentreSelection

/-!
Thin-shell centre selection.  Radii: rd = dangerous, ri = inner shell,
r = outer shell, R = hash query.  Multiplicities count even coincident
centres separately; no assumption on distinctness is needed. The centres
are chosen simultaneously for all vertices of any given finite point cloud.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real
namespace TruthMines.Results.ProgressionColors.Centres

theorem exists_centres {X E : Type} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n m L T B : ℕ} (u : X → Fin m → E) {rd ri r R : ℝ}
    (hdim : Module.finrank ℝ E = n) (hrd : rd ≤ ri) (hri : 0 < ri) (hir : ri ≤ r) (hrR : r ≤ R)
    (hsmall : (ri/r)^n ≤ exp (-2500)) (hlarge : 1001*(R/r)^n ≤ B/8)
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hL : exp m ≤ L) (hL' : (L:ℝ) ≤ exp (2*m))
    (herror : (Fintype.card X : ℝ) * (exp (-exp ((m:ℝ)/2)) + exp (-(10:ℝ)*m*T)
       + L*(m:ℝ)*exp (- (B:ℝ)/2)) < 1) :
    ∃ (Q : ℕ) (C : Fin L → Fin m → Fin Q → E), 0 < Q ∧
      (∀ x, ∃ t, ∀ j, (∃ i, dist (u x j) (C t j i) ≤ r) ∧ (∀ i, ri < dist (u x j) (C t j i))) ∧
      (∀ x, #{t | m ≤ 32 * #{j | ∃ i, dist (u x j) (C t j i) ≤ rd}} < T) ∧
      (∀ x t j, #{i | dist (u x j) (C t j i) ≤ R} < B) := by
  obtain ⟨α,hα,p,point,a,ha,ha',hmid,hinner,houter⟩ := ball_model u hdim hri hir hrR
  let Q : ℕ := ⌈1000/a⌉₊
  have hQ : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  have hlo : 1000 ≤ Q * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hup : (Q:ℝ) * a ≤ 1001 := by
    have hu : (Q:ℝ) < 1000/a + 1 := Nat.ceil_lt_add_one (by positivity)
    have hu' := mul_lt_mul_of_pos_right hu ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne'] at hu'
    linarith
  let A (s : ℝ) (x : X) (j : Fin m) (b : α) := dist (u x j) (point b) ≤ s
  have h₁ (x : X) (j : Fin m) : 1000 ≤ Q * p.pr (A r x j) := by
    unfold A
    rw [hmid]
    exact hlo
  have hr : 0 < r := hri.trans_le hir
  have hR : 0 < R := hr.trans_le hrR
  have h₂ (x : X) (j : Fin m) : Q * p.pr (A ri x j) ≤ 1001 * exp (-2500) := by
    unfold A
    rw [hinner,← mul_assoc]
    exact mul_le_mul hup hsmall (by positivity) (by norm_num)
  have h₃ (x : X) (j : Fin m) : Q * p.pr (A R x j) ≤ B/8 := by
    unfold A
    rw [houter,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hup (by positivity)).trans hlarge
  obtain ⟨f,hf,hg,hh⟩ := exists_patterns p (A r) (A ri) (A R) h₁ h₂ h₃ hm hT hL hL' herror
  refine ⟨Q,fun t j i => point (f t j i),hQ,fun x => ?_,fun x => ?_,fun x t j => ?_⟩
  · obtain ⟨t,ht⟩ := hf x
    exact ⟨t,fun j => ⟨(ht j).1,fun i => lt_of_not_ge ((ht j).2 i)⟩⟩
  · apply lt_of_le_of_lt _ (hg x)
    apply card_le_card
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold danger
    apply (mem_filter.mp ht).2.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro j hj
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,i,hi.trans hrd⟩
  · exact hh x t j

end TruthMines.Results.ProgressionColors.Centres
