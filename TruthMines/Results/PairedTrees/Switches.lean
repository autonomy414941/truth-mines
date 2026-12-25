module

public import TruthMines.Results.PairedTrees.Simultaneous

/-! Switch two unused destinations in each matching. Keeping the old answer
makes this operation injective, including conditionally on every past observation. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]
variable {d : Population a b X Y} {h : Log T X Y} {x y z : X × Y} {s : Letter T}

variable {i : P s.2} {j : S s.2}

def switch (hy : d.carries y s i j) (hz : d.carries z s i j) (ω : d.Config) : d.Config :=
  (⟨_, changed hy.1 hz.1 ω.1.property⟩, ⟨_, changed hy.2 hz.2 ω.2.property⟩)

omit [Fintype T] [Fintype X] [Fintype Y] in
theorem switch_undo (hy : d.carries y s i j) (hz : d.carries z s i j) (ω : d.Config) :
    switch hy hz (switch hy hz ω) = ω := by
  apply Prod.ext
  · exact Subtype.ext (change_twice hy.1 hz.1 _)
  · exact Subtype.ext (change_twice hy.2 hz.2 _)

theorem switch_mem (hy : d.carries y s i j) (hz : d.carries z s i j)
    (fy : d.Free h y s) (fz : d.Free h z s)
    {ω : d.Config} (hw : ω ∈ pool d.query h) :
    switch hy hz ω ∈ pool d.query h := by
  refine mem_pool.mpr ?_
  rintro ⟨⟨w,u⟩,v⟩ hr
  have he : d.query ω (w, u) = v := mem_pool.mp hw _ hr
  subst v
  by_cases hl : d.live w u
  · have py := fy _ hr hl
    have pz := fz _ hr hl
    rw [hit _ hl] at py pz
    change d.query _ (w, u) = _
    rw [hit _ hl, hit ω hl]
    apply Prod.ext
    · exact change_other a d.left ω.1.val (s := u) (u := s) (x := y.1) (y := z.1) (z := w.1)
        (fun h => ⟨(py.1 h).1, (pz.1 h).1⟩) (fun h => ⟨(py.2 h).1, (pz.2 h).1⟩)
    · exact change_other b d.right ω.2.val (s := u) (u := s) (x := y.2) (y := z.2) (z := w.2)
        (fun h => ⟨(py.1 h).2, (pz.1 h).2⟩) (fun h => ⟨(py.2 h).2, (pz.2 h).2⟩)
  · simp [query, hl]

omit [Fintype T] [Fintype X] [Fintype Y] in
theorem switch_hit (hx : d.carries x s i j) (hz : d.carries z (rev s) i j) (ω : d.Config) :
    d.query (switch (opposite ω hx) hz ω) (x, s) = z := by
  rw [hit _ ⟨i, j, hx⟩]
  apply Prod.ext
  · change changeTable a d.left (rev s) (d.query ω (x, s)).1 z.1 ω.1.val x.1 s = z.1
    rw [hit ω ⟨i, j, hx⟩]
    exact change_hit _ hx.1 _
  · change changeTable b d.right (rev s) (d.query ω (x, s)).2 z.2 ω.2.val x.2 s = z.2
    rw [hit ω ⟨i, j, hx⟩]
    exact change_hit _ hx.2 _

end Population

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]
variable {d : Population a b X Y} {h : Log T X Y} {x y z : X × Y} {s : Letter T}

variable {i : P s.2} {j : S s.2}

omit [Fintype T] [Fintype X] [Fintype Y] in
theorem switch_injective (hx : d.carries x s i j) (hz : d.carries z (rev s) i j)
    (hy : d.carries y (rev s) i j) {ω η : d.Config}
    (hs : switch (opposite ω hx) hz ω = switch (opposite η hx) hy η)
    (he : d.query ω (x, s) = d.query η (x, s)) : ω = η ∧ z = y := by
  have heq : z = y := by rw [← switch_hit hx hz ω, hs, switch_hit hx hy η]
  subst y
  refine ⟨?_, rfl⟩
  have hk := congrArg (switch (opposite ω hx) hz) hs
  rw [switch_undo] at hk
  rw [hk]
  have hc : ∀ (v w : X × Y) (hv : d.carries v (rev s) i j)
      (hw : d.carries w (rev s) i j), v = w → switch hv hz = switch hw hz := by
    rintro v w hv hw rfl
    rfl
  rw [hc _ _ (opposite ω hx) (opposite η hx) he, switch_undo]

theorem switch_count (hx : d.carries x s i j) (hf : d.Free h x s)
    (F : Finset (X × Y)) (hF : ∀ z ∈ F, d.carries z (rev s) i j ∧ d.Free h z (rev s)) :
    (pool d.query h).card * F.card ≤
      ((pool d.query h).filter (fun ω => d.query ω (x, s) ∈ F)).card *
        Fintype.card (X × Y) := by
  let G := (pool d.query h).filter fun ω => d.query ω (x, s) ∈ F
  let f : (↥(pool d.query h) × ↥F) → ↥G × (X × Y) := fun w =>
    let ω := w.1.val
    let hz := (hF w.2.val w.2.property).1
    (⟨switch (opposite ω hx) hz ω, mem_filter.mpr
      ⟨switch_mem _ _ (hf.answer ⟨i, j, hx⟩ w.1.property)
        (hF _ w.2.property).2 w.1.property, by rw [switch_hit hx hz ω]; exact w.2.property⟩⟩,
      d.query ω (x, s))
  have hi : Function.Injective f := by
    intro w w' he
    have hh := switch_injective hx (hF _ w.2.property).1 (hF _ w'.2.property).1
      (ω := w.1.val) (η := w'.1.val)
      (congrArg (fun z => z.1.val) he) (congrArg Prod.snd he)
    exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
  simpa only [Fintype.card_prod, Fintype.card_coe, G] using Fintype.card_le_of_injective f hi

end Population

end TruthMines.Results.PairedTrees
