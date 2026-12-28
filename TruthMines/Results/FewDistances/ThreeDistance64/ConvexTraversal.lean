module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlaneCyclicOrder

/-! # A finite convex-position set admits a verified traversal key -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

noncomputable def planarShear (q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ+q • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

theorem planarShear_apply (q : ℝ) (x : ℝ × ℝ) :
    planarShear q x=(x.1+q*x.2,x.2) := rfl

theorem planarShear_injective (q : ℝ) : Function.Injective (planarShear q) := by
  intro a b h
  rw [planarShear_apply,planarShear_apply] at h
  have hy := congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  change a.2=b.2 at hy
  change a.1+q*a.2=b.1+q*b.2 at hx
  rw [hy] at hx
  exact Prod.ext (add_right_cancel hx) hy

theorem planarTurn_shear (q : ℝ) (a b c : ℝ × ℝ) :
    planarTurn (planarShear q a) (planarShear q b) (planarShear q c)=planarTurn a b c := by
  simp only [planarShear_apply,planarTurn,projectedArea,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem traversal_key_injOn {S : Set (ℝ × ℝ)} (L R : ℝ × ℝ)
    (hi : Set.InjOn Prod.fst S) (hR : ∀ p∈S,p.1≤R.1) :
    Set.InjOn (chordTraversalKey L R) S := by
  intro p hp q hq h
  have hpR := hR p hp
  have hqR := hR q hq
  apply hi hp hq
  by_cases hP : (chordPointAt L R p.1).2<p.2 <;>
    by_cases hQ : (chordPointAt L R q.1).2<q.2 <;>
    simp only [chordTraversalKey,hP,hQ,ite_true,ite_false] at h <;> linarith only [h,hpR,hqR]

/-- The planar sweep retains its shear and two extremal points.
These also specify where the signs of the successive abscissa
increments change. -/
theorem exists_planar_sweep_key (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (hE : ∀ p∈S,p∉convexHull ℝ ((S : Set (ℝ × ℝ)) \ {p})) :
    ∃ (q : ℝ) (L R : ℝ × ℝ),
      let f := planarShear q
      let K (p : ℝ × ℝ) := chordTraversalKey L R (f p)
      L∈S.image f ∧ R∈S.image f ∧
      Set.InjOn (fun p => (f p).1) (S : Set (ℝ × ℝ)) ∧
      (∀ p∈S,L.1≤(f p).1 ∧ (f p).1≤R.1) ∧
      Set.InjOn K (S : Set (ℝ × ℝ)) ∧
      ∀ a∈S,∀ b∈S,∀ c∈S,K a < K b → K b < K c → 0<planarTurn a b c := by
  classical
  obtain ⟨q,hq⟩ := exists_separating_planar_shear S
  let f := planarShear q
  let Q := S.image f
  have hQN : Q.Nonempty := hS.image f
  have hQ (x : ℝ × ℝ) (hx : x∈S) : f x∈Q := Finset.mem_image_of_mem _ hx
  have hI : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) := by
    intro a ha b hb abi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have he : x.1+q*x.2=y.1+q*y.2 := abi
    rw [hq hx hy he]
  have hQE (p : ℝ × ℝ) (hp : p∈(Q : Set (ℝ × ℝ))) :
      p∉convexHull ℝ ((Q : Set (ℝ × ℝ)) \ {p}) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hf : Function.Injective f := planarShear_injective q
    have hEQ : ((Q : Set (ℝ × ℝ)) \ {f x})=f '' ((S : Set (ℝ × ℝ)) \ {x}) := by
      ext y
      constructor
      · rintro ⟨hy,hn⟩
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨z,⟨hz,fun he => hn (by rw [Set.mem_singleton_iff.mp he]; exact Set.mem_singleton _)⟩,rfl⟩
      · rintro ⟨z,⟨hz,hn⟩,rfl⟩
        exact ⟨hQ z hz,fun he => hn (Set.mem_singleton_iff.mpr (hf (Set.mem_singleton_iff.mp he)))⟩
    rw [hEQ,← f.image_convexHull]
    rintro ⟨z,hz,he⟩
    exact hE x hx ((hf he) ▸ hz)
  obtain ⟨L,hL,hmin⟩ := Finset.exists_min_image Q Prod.fst hQN
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image Q Prod.fst hQN
  have hBounds (p : ℝ × ℝ) (hp : p∈(Q : Set (ℝ × ℝ))) :
      L.1≤p.1 ∧ p.1≤R.1 := ⟨hmin p hp,hmax p hp⟩
  let K (p : ℝ × ℝ) := chordTraversalKey L R (f p)
  refine ⟨q,L,R,hL,hR,?_,fun p hp => hBounds (f p) (hQ p hp),?_,?_⟩
  · intro a ha b hb he
    exact planarShear_injective q (hI (hQ a ha) (hQ b hb) he)
  · intro x hx y hy he
    exact planarShear_injective q (traversal_key_injOn L R hI (fun z hz => (hBounds z hz).2)
      (hQ x hx) (hQ y hy) he)
  · intro a ha b hb c hc hab hbc
    have H := positive_turn_of_traversal_order hQE hL hR hBounds hI
      (hQ a ha) (hQ b hb) (hQ c hc) hab hbc
    change 0<planarTurn (planarShear q a) (planarShear q b) (planarShear q c) at H
    rwa [planarTurn_shear] at H

end TruthMines.FewDistances.ThreeDistance64
