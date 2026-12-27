module

public import TruthMines.Results.WeylBlackLens.MassScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The metric and period tests at a fixed point retain their normalization
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace MassScale

variable (s : MassScale)

variable {F : ℝ → Mat} {i y p f h : ℝ}

theorem time (ht : Tendsto (fun x => test (F x) ⟨-1,0,p⟩ ⟨-1,0,p⟩) (𝓝[≠] i) (𝓝 y)) :
    Tendsto (fun x => test (s.profile F x) ⟨-1,0,p/s.r⟩ ⟨-1,0,p/s.r⟩)
      (𝓝[≠] (s.down i)) (𝓝 y) := by
  apply (ht.comp (s.near i)).congr
  intro x
  simp [profile,applyScale,test,factor]
  field_simp [s.pos.ne']

theorem mixed (ht : Tendsto (fun x => test (F x) ⟨-1,0,p⟩ ⟨0,-1,f⟩) (𝓝[≠] i) (𝓝 0)) :
    Tendsto (fun x => test (s.profile F x) ⟨-1,0,p/s.r⟩ ⟨0,-1,f/s.μ⟩)
      (𝓝[≠] (s.down i)) (𝓝 0) := by
  have hl := (ht.comp (s.near i)).div_const s.r
  rw [zero_div] at hl
  apply hl.congr
  intro x
  simp [profile,applyScale,test,factor,μ]
  field_simp [s.pos.ne']

theorem scale_angle (M : Mat) (f : ℝ) :
    test (s.applyScale M) ⟨0,-1,f/s.μ⟩ ⟨0,-1,f/s.μ⟩ =
      test M ⟨0,-1,f⟩ ⟨0,-1,f⟩ / s.μ := by
  simp [applyScale,test,factor,μ]
  field_simp [s.pos.ne']

theorem angle (ht : Tendsto (fun x => test (F x) ⟨0,-1,f⟩ ⟨0,-1,f⟩) (𝓝[≠] i) (𝓝 0)) :
    Tendsto (fun x => test (s.profile F x) ⟨0,-1,f/s.μ⟩ ⟨0,-1,f/s.μ⟩)
      (𝓝[≠] (s.down i)) (𝓝 0) := by
  have hl := (ht.comp (s.near i)).div_const s.μ
  rw [zero_div] at hl
  exact hl.congr (fun _ => (s.scale_angle _ _).symm)

theorem period (ht : Tendsto (fun x => (x-i)*F x 2 2) (𝓝[≠] i) (𝓝 y)) :
    Tendsto (fun x => (x-s.down i)*s.profile F x 2 2) (𝓝[≠] (s.down i)) (𝓝 y) := by
  apply (ht.comp (s.near i)).congr
  intro x
  simp [profile,applyScale,factor,down,up,μ]
  field_simp [s.pos.ne']

theorem clock (ht : Tendsto (fun x => F (h-x) 0 0) (𝓝[≠] i) (𝓝 y)) :
    Tendsto (fun x => s.profile F (s.down h-x) 0 0) (𝓝[≠] (s.down i)) (𝓝 y) := by
  apply (ht.comp (s.near i)).congr
  intro x
  simp [profile,applyScale,factor,s.up_sub]

end MassScale

/-! ## The torus lattice and complete ordered diagrams are invariant under scaling -/

namespace MassScale

variable (s : MassScale)

@[simp] theorem erased {T : Finset ℝ} {x i : ℝ} :
    s.down x ∈ (s.sites T).erase (s.down i) ↔ x ∈ T.erase i := by
  simp only [Finset.mem_erase,ne_eq,s.down_inj.eq_iff,s.mem_sites]

theorem last {A : Side} {x : ℝ}
    (hm : ∀ i ∈ (s.side A).sites.erase (s.side A).tip, i ≤ s.down x) :
    ∀ i ∈ A.sites.erase A.tip, i ≤ x := by
  intro i hi
  exact s.down_le.mp (hm _ (s.erased.mpr hi))

theorem lattice {A : Side} {out : ℤ × ℤ} (h : A.lattice out) :
    (s.side A).lattice out := by
  constructor
  · simpa [side] using! h.1
  constructor
  · intro i
    induction i using s.all_down with
    | h i => simpa [side] using! h.2.1 i
  intro i
  induction i using s.all_down with
  | h i =>
    intro hi j
    induction j using s.all_down with
    | h j =>
      intro hj hlt hb
      simp only [side,up_down]
      refine h.2.2 _ (s.mem_sites.mp hi) _ (s.mem_sites.mp hj) (s.down_lt.mp hlt) ?_
      intro k hk
      simpa using! hb _ (s.mem_sites.mpr hk)

theorem rod_lists (A : Side) (r : ℝ → ℝ → Prop) [DecidableRel r]
    [IsTrans ℝ r] [Std.Antisymm r] [Std.Total r]
    (hr : ∀ a b, r a b ↔ r (s.down a) (s.down b)) :
    ((s.side A).sites.sort r).map (s.side A).rod = (A.sites.sort r).map A.rod := by
  have he := Finset.map_sort s.coordinate A.sites r r (fun a _ b _ => hr a b)
  rw [side,sites,← he,List.map_map]
  congr 1
  funext x
  simp [coordinate]

theorem diagram (e : Rods) : (s.rods e).diagram = e.diagram := by
  have hl := s.rod_lists e.A (· ≥ ·) (fun _ _ => s.down_le.symm)
  have hr := s.rod_lists e.B (· ≤ ·) (fun _ _ => s.down_le.symm)
  simp only [Rods.diagram,rods,hl,hr]
  simp [side]

end MassScale

/-! ## Scaling both end tests of the first finite axis -/

namespace MassScale

variable (s : MassScale)

variable {e : Rods} {F : ℝ → Mat}

theorem neighbour (e : Rods) (F : ℝ → Mat) (x : ℝ) :
    (s.rods e).neighbour (s.profile F) x = e.neighbour F (s.up x) / s.μ := by
  have he : e.A.f/s.μ + e.n*(s.down e.A.tip-x) =
      (e.A.f + e.n*(e.A.tip-s.up x)) / s.μ := by
    unfold down up
    field_simp [s.positive.ne']
  simp only [Rods.neighbour,rods,side,Test.angular,he,profile,s.scale_angle]

theorem balance {a b : ℝ} (hb : e.Balance F a b) :
    (s.rods e).Balance (s.profile F) a b := by
  constructor
  · change Tendsto _ (𝓝[≠] (s.down e.A.tip)) (𝓝 (a/e.A.lapse (s.up (s.down e.A.tip))))
    rw [s.up_down]
    apply (hb.first.comp (s.near e.A.tip)).congr
    intro x
    rw [s.neighbour]
    change e.neighbour F (s.up x) / (e.A.tip-s.up x) =
      e.neighbour F (s.up x) / s.μ / (s.down e.A.tip-x)
    rw [← div_div_div_cancel_right₀ s.positive.ne',
      sub_div,show s.up x/s.μ = x from s.down_up x]
    rfl
  intro t
  induction t using s.all_down with
  | h t =>
    intro ht hlast hh
    have hc := hb.next t (s.erased.mp ht) (s.last (A := e.A) hlast) (s.down_lt.mp hh)
    have hl := (hc.comp (s.near t)).div_const (s.μ^2)
    have he : a*((s.rods e).A.tip-s.down t)^2/(b*(s.rods e).A.lapse (s.down t)) =
        a*(e.A.tip-t)^2/(b*e.A.lapse t) / s.μ^2 := by
      simp only [rods,side,s.up_down]
      unfold down
      rw [← sub_div,div_pow,← mul_div_assoc,div_right_comm]
    rw [he]
    apply hl.congr
    intro x
    rw [s.neighbour]
    dsimp only [Function.comp_apply,up,down]
    field_simp [s.positive.ne']

end MassScale

end

end TruthMines.Results.WeylBlackLens
