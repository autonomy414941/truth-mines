module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.FourRendezvous.Stability

/-!
# A slow rectangle forces large closed degrees

The linear obstruction makes the smaller side of a stable rectangle
almost invariant under short returns. The larger side can reach every
vertex. Double counting then forces the maximum closed degree to be
almost the entire rank. We also transport the degree estimate to every
vertex of every short image.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {R X Y : Finset Q} {v u : List α} {q t B e D : ℕ}

private lemma doubled_count {m n a : ℕ} (hm : m ≤ n) (hq : 0 < q)
    (hD : D + 8*(n/q+1) ≤ m) (ha : 6*(n/q+1) ≤ a)
    (h : m*(a - 2*(n/q^2)) ≤ a*D) : False := by
  have hh : q^2 * (n/q^2*m) < q^2 * (n/q+1)^2 := by
    have hu := Nat.mul_le_mul (Nat.mul_div_le n (q^2)) hm
    have hv := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ n hq) (by decide : 2 ≠ 0)
    rw [mul_pow] at hv
    rw [← mul_assoc]
    exact hu.trans_lt (by rwa [← sq])
  have hh' := Nat.lt_of_mul_lt_mul_left hh
  have hl := Nat.mul_le_mul_left m (show a ≤ a - 2*(n/q^2) + 2*(n/q^2) by omega)
  linarith only [hh',hl,h,Nat.mul_le_mul_left a hD,Nat.mul_le_mul_right (n/q+1) ha,
    Nat.zero_le ((n/q+1)^2)]

private lemma total_degree (hsc : A.IsStronglyConnected)
    (hR : R = A.image univ v) (hB : Fintype.card Q + 1 + v.length ≤ B)
    (f : Rectangle A R (t+2*B) X Y)
    (hd : ∀ x ∈ R, #(bipartiteAbove (Slow A t) R x) ≤ D)
    {r : ℕ} (hc : ∀ u, Return A R B u → X.card ≤ #(X ∩ A.image X u) + r) :
    R.card*(X.card-r) ≤ X.card*D := by
  have hh (y : Q) (hy : y ∈ R) : X.card-r ≤ #(bipartiteAbove (Slow A t) X y) := by
    obtain ⟨z,hz⟩ := f.yr
    obtain ⟨w,hw,he⟩ := has_return hsc hB z (hR ▸ hy : y ∈ A.image univ v)
    rw [← hR] at hw
    have g := f.shift (show w.length+t ≤ t+2*B by have := hw.1; omega) hw.2
    have hsub : X ∩ A.image X w ⊆ bipartiteAbove (Slow A t) X y := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      exact (mem_bipartiteAbove _).mpr ⟨hx,(g.cross x hx' y (A.mem_image.mpr ⟨z,hz,he⟩)).symm⟩
    exact (Nat.sub_le_iff_le_add.mpr (hc _ hw)).trans (card_le_card hsub)
  have he := count_ge_of_degree (Subset.refl R) hh
  have : Std.Symm (Slow A t) := ⟨fun _ _ h => Slow.symm h⟩
  rw [Rel.card_interedges_comm (r := Slow A t)] at he
  exact he.trans (count_le_of_degree fun x hx => hd x (f.left hx))

/-- The two sides can be different. Taking them equal gives a degree
estimate for a slow clique. -/
lemma rectangle_degree (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hR : R = A.image univ v) (hB : Fintype.card Q + 1 + v.length ≤ B)
    (hq : 0 < q) (he : steps q * e ≤ Fintype.card Q)
    (hloss : ∀ u, Return A R (2*B) u → R.card ≤ #(A.image R u) + e)
    (f : Rectangle A R (t+steps q*(2*B)) X Y) :
    ∃ x ∈ R, min R.card (X.card+Y.card) ≤
      #(bipartiteAbove (Slow A t) R x) + 8*(Fintype.card Q/q+1) := by
  let n := Fintype.card Q
  obtain ⟨x,hx,hmax⟩ := exists_max_image R (fun x => #(bipartiteAbove (Slow A t) R x))
    (f.xl.mono f.left)
  refine ⟨x,hx,?_⟩
  let D := #(bipartiteAbove (Slow A t) R x)
  by_contra! h
  have hm : D + 8*(n/q+1) ≤ R.card := (lt_min_iff.mp h).1.le
  have hxy : D + 8*(n/q+1) ≤ X.card+Y.card := (lt_min_iff.mp h).2.le
  have hr : R.card ≤ n := card_le_univ _
  obtain ⟨s,U,V,ht,g,hUV,hs,hpeak⟩ := stable_rectangle hr (by omega) hq f hxy
  have hd (y : Q) (hy : y ∈ R) : #(bipartiteAbove (Slow A s) R y) ≤ D := by
    apply le_trans _ (hmax y hy)
    apply card_le_card
    intro z hz
    obtain ⟨hz,hz'⟩ := (mem_bipartiteAbove _).mp hz
    exact (mem_bipartiteAbove _).mpr ⟨hz,fun hh => hz' (A.areMergedWithin_mono ht hh)⟩
  have hv := (g.mono (Nat.le_add_right _ _)).right_le hd
  have ha : 6*(n/q+1) ≤ U.card := by omega
  have hover := large_overlap hr hq he hloss hd g hUV hs hpeak
  have hl : n/q^2 ≤ n/q := Nat.div_le_div_left (Nat.le_self_pow (by decide) _) hq
  have hc := common_class (r := 2*(n/q^2)) hsync hsc hR hB g.left g.xl
    (by omega) (by have : e ≤ n/q^2 := loss_le hq he; omega)
    (fun u hu => hloss u (hu.mono (by omega))) hover
  exact doubled_count hr hq hm ha (total_degree hsc hR hB g hd hc)

omit [Fintype Q] in
/-- Transport along a word taking the chosen vertex to the prescribed
vertex, with only the loss in rank as a penalty. -/
lemma degree_transport {s : ℕ} {S : Finset Q} {x : Q}
    (hu : u.length + t ≤ s) (hsub : A.image R u ⊆ S) (he : R.card ≤ #(A.image R u) + e) :
    #(bipartiteAbove (Slow A s) R x) ≤ #(bipartiteAbove (Slow A t) S (A.eval x u)) + e := by
  have h : bipartiteAbove (Slow A s) R x ⊆ R := filter_subset _ _
  refine (loss_on_subset h he).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := A.mem_image.mp hz
  obtain ⟨hy,hs⟩ := (mem_bipartiteAbove _).mp hy
  refine (mem_bipartiteAbove _).mpr ⟨hsub (A.mem_image.mpr ⟨y,hy,rfl⟩),?_⟩
  rintro ⟨hne,w,hw,hw'⟩
  exact hs ⟨fun h => hne (by rw [h]),u ++ w,by rw [List.length_append]; omega,by simpa using hw'⟩

lemma all_degrees (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hR : R = A.image univ v) (hB : Fintype.card Q + 1 + v.length ≤ B)
    (hq : 0 < q) (he : steps q * e ≤ Fintype.card Q)
    (hloss : ∀ u : List α, u.length ≤ 2*B → R.card ≤ #(A.image R u) + e)
    (f : Rectangle A R (t+2*B+steps q*(2*B)) X Y)
    (hu : u.length ≤ B) {y : Q} (hy : y ∈ A.image R u) :
    min R.card (X.card+Y.card) ≤
      #(bipartiteAbove (Slow A t) (A.image R u) y) + 8*(Fintype.card Q/q+1) + e := by
  obtain ⟨x,_,hd⟩ := rectangle_degree hsync hsc hR hB hq he (fun w hw => hloss w hw.1) f
  obtain ⟨z,hz,rfl⟩ := A.mem_image.mp hy
  obtain ⟨w,hw,hw'⟩ := has_return hsc hB x (hR ▸ hz : z ∈ A.image univ v)
  rw [← hR] at hw
  have hlen : (w ++ u).length ≤ 2*B := by rw [List.length_append]; have := hw.1; omega
  have hs : A.image R (w ++ u) ⊆ A.image R u := by
    rw [A.image_append]
    exact A.image_subset_image hw.2 _
  have hh := degree_transport (x := x) (show (w ++ u).length+t ≤ t+2*B by omega)
    hs (hloss _ hlen)
  rw [A.eval_append,hw'] at hh
  omega

end TruthMines.Results.FourRendezvous
