module

public import TruthMines.Results.TriangulatedCycle.Waves

/-!
# From projected area to vertices, independently of genus

Choose one representative per point of a diamond in the (X,Y) image.
An edge with constant X touching this set has at most three possible
representative endpoints once the other end is fixed, and only one if
both ends are representatives and we orient by increasing Y. Every
triangle with two representatives contains such an edge.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] [Fintype V] {m k : ℕ} {K : Filling V F m}
  {X Y : V → ℤ}

private theorem grid_point (hm : 0 < m) (hk : 12*k ≤ m)
    (hX : Trace K k 1 X (tooth k 0)) (hY : Trace K k 1 Y (tooth k (3*k)))
    {s : ℕ} (hs : s < 6*k) {q : ℤ} (hq : q ∈ ribbon k 0 (tooth k (3*k)) s) :
    ∃ v, (X v, Y v) = ((s : ℤ), q) := by
  have h := mem_Ico.mp hq
  obtain ⟨f, hf⟩ := Filling.slice hm hk hX hY h.1 h.2 (by omega) (ribbon_pos hq) hs true
  obtain ⟨ha,hb,_,hl,hr⟩ := hf
  have hab := (base_edges (K := K) X f).1
  have hy := hY.short hab
  have hy' := hY.short hab.symm
  let r := base X (K.face f)
  by_cases h : Y r.a = q
  · exact ⟨r.a, Prod.ext ha h⟩
  · exact ⟨r.b, Prod.ext hb (by unfold r at *; dsimp; omega)⟩

private theorem representatives (hm : 0 < m) (hk : 12*k ≤ m)
    (hX : Trace K k 1 X (tooth k 0)) (hY : Trace K k 1 Y (tooth k (3*k))) :
    ∃ R : Finset V, #R = 18*k^2 ∧ Set.InjOn (fun v ↦ (X v, Y v)) ↑R := by
  let _ : Nonempty V := ⟨K.rim 0⟩
  let p (v : V) := (X v, Y v)
  let r := Function.invFun p
  let row (s : ℕ) := (ribbon k 0 (tooth k (3*k)) s).image (Prod.mk (s : ℤ))
  let D := (range (6*k)).biUnion row
  have hD (z : ℤ × ℤ) (hz : z ∈ D) : p (r z) = z := by
    obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    exact Function.invFun_eq (grid_point hm hk hX hY (mem_range.mp hs) hq)
  have hr : Set.InjOn r ↑D := by
    intro x hx y hy he
    rw [← hD x hx, ← hD y hy, he]
  refine ⟨D.image r, ?_, ?_⟩
  · rw [card_image_of_injOn hr, ← cross_sweep]
    unfold D sweep
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      exact card_image_of_injOn fun _ _ _ _ he ↦ (Prod.mk.inj he).2
    · intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro z hi hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,hb⟩ := mem_image.mp hj
      exact hij (Nat.cast_injective (Prod.mk.inj hb).1.symm)
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change p (r a) = p (r b) at he
    rw [hD a ha, hD b hb] at he
    rw [he]

private def neighbors (X Y : V → ℤ) (R : Finset V) (x : V) : Finset V :=
  R.filter fun y ↦ X y = X x ∧ Y y ∈ Icc (Y x - 1) (Y x + 1) ∧ (x ∈ R → Y y = Y x + 1)

private def selected (K : Filling V F m) (X Y : V → ℤ) (R : Finset V) : Finset F :=
  univ.biUnion fun x ↦ (neighbors X Y R x).biUnion (K.star x)

private theorem selected_le {R : Finset V} (hR : Set.InjOn (fun v ↦ (X v, Y v)) ↑R)
    (K : Filling V F m) : #(selected K X Y R) ≤ #R * 2 + #Rᶜ * 6 := by
  have hn (x : V) : #(neighbors X Y R x) ≤ if x ∈ R then 1 else 3 := by
    let T := if x ∈ R then ({Y x + 1} : Finset ℤ) else Icc (Y x-1) (Y x+1)
    have ht : #T ≤ if x ∈ R then 1 else 3 := by
      unfold T
      split <;> simp only [card_singleton, Int.card_Icc] <;> omega
    apply le_trans _ ht
    apply card_le_card_of_injOn Y
    · intro y hy
      obtain ⟨_,_,h,hy'⟩ := mem_filter.mp hy
      unfold T
      split
      · exact mem_singleton.mpr (hy' (by assumption))
      · exact h
    · intro y hy z hz he
      obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hy
      obtain ⟨h₃,h₄,_⟩ := mem_filter.mp hz
      exact hR h₁ h₃ (Prod.ext (h₂.trans h₄.symm) he)
  have hstar (x : V) : #((neighbors X Y R x).biUnion (K.star x)) ≤
      #(neighbors X Y R x) * 2 := by
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using
      sum_le_card_nsmul (neighbors X Y R x) (fun y ↦ #(K.star x y)) 2
        (fun y _ ↦ K.star_le x y)
  apply card_biUnion_le.trans
  rw [← sum_add_sum_compl R]
  apply Nat.add_le_add
  · rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have := hn x
    rw [ite_eq_left hx] at this
    have := hstar x
    omega
  · rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have := hn x
    rw [ite_eq_right (mem_compl.mp hx)] at this
    have := hstar x
    omega

private theorem excluded_edge {R : Finset V} (hR : Set.InjOn (fun v ↦ (X v, Y v)) ↑R)
    (hY : Short K.graph 1 Y) {f : F} (hf : f ∉ selected K X Y R)
    {x y : V} (he : K.graph.Adj x y) (ha : f ∈ K.star x y) (hb : f ∈ K.star y x)
    (hx : X x = X y) : x ∉ R ∧ y ∉ R := by
  have hy := hY he
  have hy' := hY he.symm
  have hxy : y ∈ R → x ∈ R ∧ Y y ≠ Y x + 1 := by
    intro h
    by_contra! h'
    exact hf (mem_biUnion.mpr ⟨x, mem_univ _, mem_biUnion.mpr ⟨y,
      mem_filter.mpr ⟨h,hx.symm,mem_Icc.mpr (by omega),h'⟩,ha⟩⟩)
  have hyx : x ∈ R → y ∈ R ∧ Y x ≠ Y y + 1 := by
    intro h
    by_contra! h'
    exact hf (mem_biUnion.mpr ⟨y, mem_univ _, mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨h,hx,mem_Icc.mpr (by omega),h'⟩,hb⟩⟩)
  have hn : x ∉ R := by
    intro h
    have := (hyx h).2
    have := (hxy (hyx h).1).2
    exact he.ne (hR h (hyx h).1 (Prod.ext hx (by dsimp; omega)))
  exact ⟨hn, fun h ↦ hn (hxy h).1⟩

private theorem selected_covers {R : Finset V} (hR : Set.InjOn (fun v ↦ (X v, Y v)) ↑R)
    (hX : Short K.graph 1 X) (hY : Short K.graph 1 Y) :
    Covers K (selected K X Y R) Rᶜ := by
  intro f hf H
  obtain ⟨ha,hb,hc⟩ := K.sides f
  have hab := excluded_edge hR hY hf ha (K.mem_star f (by simp)) (K.mem_star f (by simp))
  have hbc := excluded_edge hR hY hf hb (K.mem_star f (by simp)) (K.mem_star f (by simp))
  have hca := excluded_edge hR hY hf hc (K.mem_star f (by simp)) (K.mem_star f (by simp))
  have h : X (K.face f).a = X (K.face f).b ∨ X (K.face f).b = X (K.face f).c ∨
      X (K.face f).c = X (K.face f).a := by
    have := hX ha
    have := hX ha.symm
    have := hX hb
    have := hX hb.symm
    have := hX hc
    have := hX hc.symm
    omega
  simp only [base, mem_compl]
  split_ifs <;> (try simp only [Triangle.rotate]) <;> tauto

/-- At most 2V+4B selected faces suffice. All the others can be
covered by charging the B vertices left out of the diamond. -/
theorem select (hm : 0 < m) (hk : 12*k ≤ m)
    (hX : Trace K k 1 X (tooth k 0)) (hY : Trace K k 1 Y (tooth k (3*k))) :
    ∃ (G : Finset F) (B : Finset V), Covers K G B ∧
      18*k^2 + #B = Fintype.card V ∧ #G ≤ 2*Fintype.card V + 4*#B := by
  obtain ⟨R,hc,hr⟩ := representatives hm hk hX hY
  refine ⟨_, _, selected_covers hr hX.short hY.short, ?_, ?_⟩
  · rw [← hc, card_add_card_compl]
  · have := selected_le hr K
    have := card_add_card_compl R
    omega

end TruthMines.Results.TriangulatedCycle
