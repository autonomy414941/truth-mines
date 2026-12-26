module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.CensusCoverage
import Mathlib.Tactic.Ring

/-!
# Framed unordered arcs in the projective plane

The three coordinate points belong to the fixed frame. Every remaining point
has a unique affine representative `(1,a,b)`. One of these is `(1,1,1)`.
The tests below are the determinants of triples involving zero, one or two
of the coordinate points, expanded along the coordinate rows.
-/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

def planeAffine (p : K9Point) : Fin 3 → K9 := ![1,decodeK9 p.1.val,decodeK9 p.2.val]

/-- The determinant of three affine point representatives, in difference form. -/
theorem affine_plane_det (p q r : K9Point) :
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det =
      (decodeK9 q.1.val - decodeK9 p.1.val) * (decodeK9 r.2.val - decodeK9 p.2.val) -
      (decodeK9 r.1.val - decodeK9 p.1.val) * (decodeK9 q.2.val - decodeK9 p.2.val) := by
  simp [Matrix.det_fin_three, planeAffine]
  ring

/-- The three minors using one coordinate point respectively test the ratio,
second coordinate and first coordinate of two affine points. -/
theorem axis_plane_det (p q : K9Point) (i : Fin 3) :
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det =
      ![decodeK9 p.1.val * decodeK9 q.2.val - decodeK9 q.1.val * decodeK9 p.2.val,
        decodeK9 p.2.val - decodeK9 q.2.val, decodeK9 q.1.val - decodeK9 p.1.val] i := by
  fin_cases i <;> simp [Matrix.det_fin_three, planeAffine, Matrix.one_apply] <;> ring

/-- Five unordered affine labels, including the fourth frame point, for which
every geometric triple has nonzero determinant. The coordinate axes supply
the other three labels. -/
structure IsFramedPlaneArc (s : Finset K9Point) : Prop where
  card_eq : s.card = 5
  fixed : (1,1) ∈ s
  nonzero : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0
  distinct : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2
  ratio : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2
  area : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r →
    mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)

private theorem codeMul_decode : ∀ p q : Fin 9,
    decodeK9 (mulCode9 p q).val = decodeK9 p.val * decodeK9 q.val := by decide
private theorem codeSub_decode : ∀ p q : Fin 9,
    decodeK9 (subCode9 p q).val = decodeK9 p.val - decodeK9 q.val := by decide

private theorem decode_inj : Function.Injective (fun p : Fin 9 => decodeK9 p.val) :=
  (show Function.LeftInverse encodeK9 (fun p : Fin 9 => decodeK9 p.val) from encodeK9_decodeK9).injective

/-- Noncollinearity in homogeneous coordinates. According to how many of the
three chosen points are coordinate points, the relevant determinant has zero,
one, or two coordinate rows. The three coordinate rows form the identity. -/
def PlaneTriplesIndependent (s : Finset K9Point) : Prop :=
  (∀ p ∈ s, ∀ i j : Fin 3, i ≠ j →
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, (1 : Matrix (Fin 3) (Fin 3) K9) j,
      planeAffine p]).det ≠ 0) ∧
  (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ i : Fin 3,
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det ≠ 0) ∧
  (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r →
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det ≠ 0)

private theorem ne_zero_decode (x : Fin 9) : decodeK9 x.val ≠ 0 ↔ x ≠ 0 := by
  change decodeK9 x.val ≠ decodeK9 (0 : Fin 9).val ↔ _
  exact decode_inj.ne_iff

private theorem two_axis_iff (p : K9Point) :
    (∀ i j : Fin 3, i ≠ j →
      (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, (1 : Matrix (Fin 3) (Fin 3) K9) j,
        planeAffine p]).det ≠ 0) ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  constructor
  · intro h
    constructor
    · simpa [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode] using
        h 0 2 (by decide)
    · simpa [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode] using
        h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode]

private theorem one_axis_iff (p q : K9Point) :
    (∀ i : Fin 3,
      (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det ≠ 0) ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2 := by
  have hc : mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2 ↔
      decodeK9 p.1.val * decodeK9 q.2.val ≠ decodeK9 q.1.val * decodeK9 p.2.val := by
    rw [← codeMul_decode, ← codeMul_decode]
    exact decode_inj.ne_iff.symm
  simp only [axis_plane_det]
  constructor
  · intro h
    exact ⟨(decode_inj.ne_iff.mp (sub_ne_zero.mp (h 2))).symm,
      decode_inj.ne_iff.mp (sub_ne_zero.mp (h 1)), hc.mpr (sub_ne_zero.mp (h 0))⟩
  · rintro ⟨h₁,h₂,h₃⟩ i
    fin_cases i
    · exact sub_ne_zero.mpr (hc.mp h₃)
    · exact sub_ne_zero.mpr (decode_inj.ne h₂)
    · exact sub_ne_zero.mpr (decode_inj.ne h₁.symm)

private theorem three_affine_iff (p q r : K9Point) :
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det ≠ 0 ↔
    mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2) := by
  rw [affine_plane_det, sub_ne_zero]
  simpa only [codeMul_decode, codeSub_decode] using (decode_inj.ne_iff
    (x := mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2))
    (y := mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)))

/-- The finite-plane census predicates are precisely the projective determinant tests. -/
theorem framedPlaneArc_iff_determinants (s : Finset K9Point) :
    IsFramedPlaneArc s ↔ s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s := by
  constructor
  · intro h
    refine ⟨h.card_eq,h.fixed,fun p hp => (two_axis_iff p).mpr (h.nonzero p hp), ?_, ?_⟩
    · intro p hp q hq hn
      exact (one_axis_iff p q).mpr ⟨(h.distinct p hp q hq hn).1,
        (h.distinct p hp q hq hn).2,h.ratio p hp q hq hn⟩
    · intro p hp q hq r hr hpq hpr hqr
      exact (three_affine_iff p q r).mpr (h.area p hp q hq r hr hpq hpr hqr)
  · rintro ⟨hc,hf,h1,h2,h3⟩
    refine ⟨hc,hf,fun p hp => (two_axis_iff p).mp (h1 p hp), ?_, ?_, ?_⟩
    · intro p hp q hq hn
      have hh := (one_axis_iff p q).mp (h2 p hp q hq hn)
      exact ⟨hh.1,hh.2.1⟩
    · exact fun p hp q hq hn => ((one_axis_iff p q).mp (h2 p hp q hq hn)).2.2
    · exact fun p hp q hq r hr hpq hpr hqr =>
        (three_affine_iff p q r).mp (h3 p hp q hq r hr hpq hpr hqr)

/-- Arbitrary unordered frames have a unique ordering by their first
coordinates. The resulting five affine points occur in the checked census. -/
theorem framedPlaneArc_mem {s : Finset K9Point} (h : IsFramedPlaneArc s) :
    ∃ k ∈ census9, k.toFinset = s := by
  classical
  let A := s.image Prod.fst
  have hinj : Set.InjOn Prod.fst (s : Set K9Point) := fun p hp q hq he =>
    Classical.byContradiction fun hn => (h.distinct p hp q hq hn).1 he
  have hA : A.card = 5 := (card_image_of_injOn hinj).trans h.card_eq
  let c := A.orderIsoOfFin hA
  have hex (i : Fin 5) : ∃ p ∈ s, p.1 = (c i).val := mem_image.mp (c i).property
  choose p hp hc using hex
  have hp_inj : Function.Injective p := fun i j he => c.injective (Subtype.ext
    ((hc i).symm.trans ((congrArg Prod.fst he).trans (hc j))))
  have hmono : StrictMono (fun i => (p i).1) := fun i j hi => by
    change (p i).1 < (p j).1
    rw [hc i, hc j]
    exact c.strictMono hi
  have hsur (x : K9Point) (hx : x ∈ s) : ∃ i, p i = x := by
    obtain ⟨i,hi⟩ := c.surjective ⟨x.1,mem_image_of_mem _ hx⟩
    exact ⟨i,hinj (hp i) hx ((hc i).trans (congrArg Subtype.val hi))⟩
  obtain ⟨i,hi⟩ := hsur _ h.fixed
  have hle := hmono.monotone (Fin.zero_le i)
  rw [hi] at hle
  have hfst : (p 0).1 = 1 := by
    have hn := (h.nonzero _ (hp 0)).1
    change (p 0).1 ≤ 1 at hle
    omega
  have hp0 : p 0 = (1,1) := hinj (hp 0) h.fixed hfst
  let a (i : Fin 5) := decodeK9 (p i).1.val
  let b (i : Fin 5) := decodeK9 (p i).2.val
  have ha0 : a 0 = 1 := by dsimp [a]; rw [hp0]; rfl
  have hb0 : b 0 = 1 := by dsimp [b]; rw [hp0]; rfl
  have hbi : Function.Injective b := fun i j he => by
    by_contra hn
    exact (h.distinct _ (hp i) _ (hp j) (hp_inj.ne hn)).2 (decode_inj he)
  have hs : StrictMono (encodeK9 ∘ a) := fun i j hij => by simpa only [Function.comp_apply, a, encodeK9_decodeK9] using hmono hij
  have hbz (i) : b i ≠ 0 := fun hz => (h.nonzero _ (hp i)).2
    (decode_inj (hz.trans (show (0:K9) = decodeK9 (0 : Fin 9).val by rfl)))
  have hh := sortedCensus_of_minors a b ha0 hb0 hbi hs hbz (fun i j hn he => by
    apply h.ratio _ (hp i) _ (hp j) (hp_inj.ne hn)
    apply decode_inj
    simpa only [codeMul_decode] using he) (fun i j k hij hik hjk he => by
    apply h.area _ (hp i) _ (hp j) _ (hp k) (hp_inj.ne hij) (hp_inj.ne hik) (hp_inj.ne hjk)
    apply decode_inj
    simpa only [codeMul_decode, codeSub_decode] using he)
  refine ⟨List.ofFn p, ?_, ?_⟩
  · simpa only [a,b,encodeK9_decodeK9, Prod.mk.eta] using hh
  · ext x
    simp only [List.mem_toFinset, List.mem_ofFn]
    exact ⟨fun ⟨i,he⟩ => he ▸ hp i, hsur x⟩


/-- Unordered framed plane sets encoded by a particular projective orbit. -/
def planeOrbitSets (r : Fin 2) : Finset (Finset K9Point) :=
  ((orbits9.filter (fun d => d.representative == r)).map (fun d => d.key.toFinset)).toFinset

private theorem area_swap23 {p q r : K9Point}
    (h : mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)) :
    mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2) ≠
      mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) := h.symm

private theorem area_swap12 {p q r : K9Point}
    (h : mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)) :
    mulCode9 (subCode9 p.1 q.1) (subCode9 r.2 q.2) ≠
      mulCode9 (subCode9 r.1 q.1) (subCode9 p.2 q.2) := by
  rw [← three_affine_iff, affine_plane_det] at h ⊢
  intro hz
  apply h
  have : (decodeK9 q.1.val - decodeK9 p.1.val) * (decodeK9 r.2.val - decodeK9 p.2.val) -
      (decodeK9 r.1.val - decodeK9 p.1.val) * (decodeK9 q.2.val - decodeK9 p.2.val) =
      -((decodeK9 p.1.val - decodeK9 q.1.val) * (decodeK9 r.2.val - decodeK9 q.2.val) -
      (decodeK9 r.1.val - decodeK9 q.1.val) * (decodeK9 p.2.val - decodeK9 q.2.val)) := by ring
  rw [this, hz, neg_zero]

private structure GoodPrefix (n : ℕ) (L : List K9Point) : Prop where
  len : L.length = n + 1
  sorted : L.Pairwise (fun p q => p.1 < q.1)
  fixed : (1, 1) ∈ L
  nonzero : ∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0
  distinct : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2
  ratio : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2
  area : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p ≠ q → p ≠ r → q ≠ r →
    mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)

private theorem goodPrefix_extend {n : ℕ} {L : List K9Point} (hL : GoodPrefix n L)
    {x : K9Point} (hx : accepts L x = true) : GoodPrefix (n + 1) (L ++ [x]) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
  obtain ⟨hx2, hpair⟩ := hx
  have hpx (p : K9Point) (hp : p ∈ L) :
      p.1 < x.1 ∧ p.2 ≠ x.2 ∧ mulCode9 p.1 x.2 ≠ mulCode9 x.1 p.2 := by
    have := (hpair p hp).1
    simpa only [pairGood, decide_eq_true_eq] using this
  have htr (p q : K9Point) (hp : p ∈ L) (hq : q ∈ L) (hpq : p.1 < q.1) :
      mulCode9 (subCode9 q.1 p.1) (subCode9 x.2 p.2) ≠
        mulCode9 (subCode9 x.1 p.1) (subCode9 q.2 p.2) := by
    have := (hpair p hp).2 q hq
    simpa only [tripleGood, hpq, ↓reduceIte, decide_eq_true_eq] using this
  have hx1 : x.1 ≠ 0 := by
    have h1 := (hpx (1, 1) hL.fixed).1
    intro hz
    rw [hz] at h1
    exact absurd h1 (by decide)
  have harea_x (p q : K9Point) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
      mulCode9 (subCode9 q.1 p.1) (subCode9 x.2 p.2) ≠
        mulCode9 (subCode9 x.1 p.1) (subCode9 q.2 p.2) := by
    rcases lt_or_gt_of_ne (hL.distinct p hp q hq hpq).1 with hlt | hgt
    · exact htr p q hp hq hlt
    · exact area_swap12 (htr q p hq hp hgt)
  refine ⟨by simp [hL.len], ?_, List.mem_append_left _ hL.fixed, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hL.sorted, List.pairwise_singleton _ _, fun p hp q hq => by
      rw [List.mem_singleton.mp hq]; exact (hpx p hp).1⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hL.nonzero p hp
    · rw [List.mem_singleton.mp hp]; exact ⟨hx1, hx2⟩
  · intro p hp q hq hpq
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    · exact hL.distinct p hp q hq hpq
    · rw [List.mem_singleton.mp hq]; exact ⟨(hpx p hp).1.ne, (hpx p hp).2.1⟩
    · rw [List.mem_singleton.mp hp]; exact ⟨(hpx q hq).1.ne', (hpx q hq).2.1.symm⟩
    · exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
  · intro p hp q hq hpq
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    · exact hL.ratio p hp q hq hpq
    · rw [List.mem_singleton.mp hq]; exact (hpx p hp).2.2
    · rw [List.mem_singleton.mp hp]; exact (hpx q hq).2.2.symm
    · exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
  · intro p hp q hq r hr hpq hpr hqr
    rcases List.mem_append.mp hp with hp | hp <;>
    rcases List.mem_append.mp hq with hq | hq <;>
    rcases List.mem_append.mp hr with hr | hr
    · exact hL.area p hp q hq r hr hpq hpr hqr
    · rw [List.mem_singleton.mp hr]; exact harea_x p q hp hq hpq
    · rw [List.mem_singleton.mp hq]; exact area_swap23 (harea_x p r hp hr hpr)
    · exact absurd (List.mem_singleton.mp hq ▸ List.mem_singleton.mp hr ▸ rfl) hqr
    · rw [List.mem_singleton.mp hp]; exact area_swap12 (area_swap23 (harea_x q r hq hr hqr))
    · exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hr ▸ rfl) hpr
    · exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
    · exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq

private theorem prefixes_good : ∀ n, ∀ L ∈ prefixes n, GoodPrefix n L
  | 0, L, hL => by
    rw [prefixes, List.mem_singleton] at hL
    subst hL
    refine ⟨rfl, List.pairwise_singleton _ _, List.mem_singleton_self _, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [List.mem_singleton.mp hp]; decide
    · intro p hp q hq hpq; exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
    · intro p hp q hq hpq; exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
    · intro p hp q hq _ _ hpq _ _; exact absurd (List.mem_singleton.mp hp ▸ List.mem_singleton.mp hq ▸ rfl) hpq
  | n + 1, L, hL => by
    rw [prefixes, List.mem_flatMap] at hL
    obtain ⟨M, hM, hLM⟩ := hL
    simp only [extend, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hLM
    obtain ⟨i, j, hj⟩ := hLM
    split at hj
    next hacc =>
      cases hj
      exact goodPrefix_extend (prefixes_good n M hM) hacc
    next => cases hj

private theorem census9_isFramedPlaneArc {k : List K9Point} (hk : k ∈ census9) :
    IsFramedPlaneArc k.toFinset := by
  have hg := prefixes_good 4 k hk
  have hnd : k.Nodup := hg.sorted.imp fun h heq => h.ne (congrArg Prod.fst heq)
  refine ⟨by rw [List.toFinset_card_of_nodup hnd, hg.len], List.mem_toFinset.mpr hg.fixed,
    fun p hp => hg.nonzero p (List.mem_toFinset.mp hp),
    fun p hp q hq => hg.distinct p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq),
    fun p hp q hq => hg.ratio p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq),
    fun p hp q hq r hr => hg.area p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)
      r (List.mem_toFinset.mp hr)⟩

private theorem extend_nodup (L : List K9Point) : (extend L).Nodup := by
  unfold extend
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_finRange 9).filterMap fun j₁ j₂ y hy₁ hy₂ => ?_
    rw [Option.mem_def] at hy₁ hy₂
    split at hy₁ <;> split at hy₂ <;> simp only [Option.some.injEq, reduceCtorEq] at hy₁ hy₂
    have h := List.append_cancel_left (hy₁.trans hy₂.symm)
    simpa using h
  · refine (List.nodup_finRange 9).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro x hx₁ hx₂
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hx₁ hx₂
    obtain ⟨j₁, h₁⟩ := hx₁
    obtain ⟨j₂, h₂⟩ := hx₂
    split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁ h₂
    have h := List.append_cancel_left (h₁.trans h₂.symm)
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    exact hne h.1

private theorem prefixes_nodup : ∀ n, (prefixes n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [prefixes, List.nodup_flatMap]
    refine ⟨fun L _ => extend_nodup L, ?_⟩
    refine (prefixes_nodup n).pairwise_of_forall_ne fun L₁ _ L₂ _ hne => ?_
    intro x hx₁ hx₂
    simp only [extend, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hx₁ hx₂
    obtain ⟨i₁, j₁, h₁⟩ := hx₁
    obtain ⟨i₂, j₂, h₂⟩ := hx₂
    split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁ h₂
    exact hne (List.append_inj_left' (h₁.trans h₂.symm) rfl)

private theorem eq_of_pairwise_lt_of_toFinset_eq :
    ∀ {l₁ l₂ : List K9Point},
      l₁.Pairwise (fun p q => p.1 < q.1) →
      l₂.Pairwise (fun p q => p.1 < q.1) →
      l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, h => by
    have : b ∈ ([] : List K9Point).toFinset := h ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
    simp at this
  | a :: as, [], _, _, h => by
    have : a ∈ ([] : List K9Point).toFinset := h.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
    simp at this
  | a :: as, b :: bs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have ha : a ∈ b :: bs := List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hb : b ∈ a :: as := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hab : a = b := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd ((h₂.1 a ha').trans (h₁.1 b hb')) (lt_irrefl _)
    subst hab
    congr 1
    apply eq_of_pairwise_lt_of_toFinset_eq h₁.2 h₂.2
    ext x
    have hx := Finset.ext_iff.mp h x
    simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
    constructor
    · intro hxa
      have hne : x ≠ a := fun e => (lt_irrefl a.1) (e ▸ h₁.1 x hxa)
      exact (hx.mp (Or.inr hxa)).resolve_left hne
    · intro hxb
      have hne : x ≠ a := fun e => (lt_irrefl a.1) (e ▸ h₂.1 x hxb)
      exact (hx.mpr (Or.inr hxb)).resolve_left hne

/-- The two explicitly counted finite sets exhaust all unordered framed plane arcs. -/
theorem framedPlaneArc_iff (s : Finset K9Point) :
    IsFramedPlaneArc s ↔ ∃ r : Fin 2, s ∈ planeOrbitSets r := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := framedPlaneArc_mem h
    rw [census9_eq_orbitKeys, List.mem_map] at hk
    obtain ⟨d,hd,rfl⟩ := hk
    exact ⟨d.representative,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨hd, by simp⟩,rfl⟩)⟩
  · rintro ⟨r,hr⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    have hk : d.key ∈ census9 := by
      rw [census9_eq_orbitKeys]
      exact List.mem_map.mpr ⟨d, (List.mem_filter.mp hd).1, rfl⟩
    exact census9_isFramedPlaneArc hk

/-- Counting unordered plane sets gives 210 in the first orbit, 105 in the
second, and 315 distinct framed arcs in total. -/
theorem framedPlaneArc_counts :
    (planeOrbitSets 0).card = 210 ∧ (planeOrbitSets 1).card = 105 ∧
    (planeOrbitSets 0 ∪ planeOrbitSets 1).card = 315 := by
  have hkeys_nodup : (orbits9.map K9Orbit.key).Nodup := by
    rw [← census9_eq_orbitKeys]; exact prefixes_nodup 4
  have hsets_nodup : (orbits9.map (fun d => d.key.toFinset)).Nodup := by
    have : orbits9.map (fun d => d.key.toFinset) = (orbits9.map K9Orbit.key).map List.toFinset := by
      rw [List.map_map]; rfl
    rw [this, List.nodup_map_iff_inj_on hkeys_nodup]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [← census9_eq_orbitKeys] at hk₁ hk₂
    exact eq_of_pairwise_lt_of_toFinset_eq (prefixes_good 4 k₁ hk₁).sorted
      (prefixes_good 4 k₂ hk₂).sorted heq
  have hcard (r : Fin 2) :
      (planeOrbitSets r).card = (orbits9.filter (fun d => d.representative == r)).length := by
    unfold planeOrbitSets
    have hnd : ((orbits9.filter (fun d => d.representative == r)).map
        (fun d => d.key.toFinset)).Nodup :=
      hsets_nodup.sublist ((List.filter_sublist).map _)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hc0 : (planeOrbitSets 0).card = 210 := (hcard 0).trans orbitSizes9.1
  have hc1 : (planeOrbitSets 1).card = 105 := (hcard 1).trans orbitSizes9.2
  have hdisj : Disjoint (planeOrbitSets 0) (planeOrbitSets 1) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs0)
    obtain ⟨d₁, hd₁, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs1)
    obtain ⟨hm0, hr0⟩ := List.mem_filter.mp hd₀
    obtain ⟨hm1, hr1⟩ := List.mem_filter.mp hd₁
    have hidx : ∀ {i j : ℕ} (hi : i < orbits9.length) (hj : j < orbits9.length),
        (orbits9[i]).key.toFinset = (orbits9[j]).key.toFinset → i = j := by
      intro i j hi hj h
      have hnd := List.pairwise_iff_getElem.mp hsets_nodup
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hnd i j (by simpa using hi) (by simpa using hj) hij (by simpa using h)
      · exact hnd j i (by simpa using hj) (by simpa using hi) hji (by simpa using h.symm)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm1
    have hij := hidx hi hj heq.symm
    subst hij
    simp only [beq_iff_eq] at hr0 hr1
    rw [hr0] at hr1
    exact absurd hr1 (by decide)
  exact ⟨hc0, hc1, by rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]⟩

/-- There are 315 unordered framed plane arcs when noncollinearity is tested
by the determinants of their actual homogeneous coordinate representatives. -/
theorem card_framed_plane_arcs :
    Nat.card {s : Finset K9Point // s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s} = 315 := by
  let U := planeOrbitSets 0 ∪ planeOrbitSets 1
  have he (s : Finset K9Point) :
      (s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s) ↔ s ∈ U := by
    rw [← framedPlaneArc_iff_determinants, framedPlaneArc_iff]
    constructor
    · rintro ⟨r,hr⟩
      fin_cases r
      · exact mem_union_left _ hr
      · exact mem_union_right _ hr
    · intro hs
      rcases mem_union.mp hs with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  have hc := Nat.card_congr (Equiv.subtypeEquivRight he)
  exact hc.trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact framedPlaneArc_counts.2.2)

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
