module

public import TruthMines.Results.PadicDynamics.Tiles

/-!
# Locating the next long substitution image

We use a new decomposition of the prefix for each precision. The
decompositions need not agree. For a fixed precision, after the tile
containing a requested position the next long tile begins within a
negligible distance of the first tile's end.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Filter
open scoped Classical

variable {A : Type} {W : A → ℕ → List ℤ} {d : ℕ → ℤ} [Sampling]
  {i j e : ℕ → ℕ} {l : List A} {a : A} {D M : ℕ}

theorem Negligible.zero : Negligible (fun _ => 0) := by
  intro k
  simpa only [mul_zero] using (eventually_gt_atTop 0).filter_mono along_le

theorem Negligible.add {x y : ℕ → ℕ} (hx : Negligible x) (hy : Negligible y) :
    Negligible (fun n => x n + y n) := by
  intro k
  filter_upwards [hx (2*k),hy (2*k)] with n hn hn'
  rw [mul_assoc] at hn hn'
  rw [mul_add]
  omega

theorem Negligible.lt {x : ℕ → ℕ} (hx : Negligible x) : ∀ᶠ n in along, x n < n := by
  simpa only [one_mul] using hx 1

/-- A fixed list of tiles occupying the interval [j,e). -/
def Segment (d : ℕ → ℤ) (W : A → ℕ → List ℤ) (j e : ℕ → ℕ) (l : List A) :=
  ∀ᶠ n in along, Spells d (j n) (expand W l n) ∧ j n + (expand W l n).length = e n

theorem Segment.head (h : Segment d W j e (a::l)) :
    ∀ᶠ n in along, Spells d (j n) (W a n) :=
  h.mono fun _ hn => Spells.left hn.1

theorem Segment.tail (h : Segment d W j e (a::l)) :
    Segment d W (fun n => j n + (W a n).length) e l := by
  filter_upwards [h] with n hn
  refine ⟨Spells.right hn.1,?_⟩
  simpa only [expand_cons,List.length_append,Nat.add_assoc] using hn.2

private theorem locate (h : Segment d W j e l)
    (hi : ∀ᶠ n in along, j n ≤ i n ∧ i n < e n) :
    ∃ (a : A) (l' : List A) (k : ℕ → ℕ), Segment d W k e (a::l') ∧
      ∀ᶠ n in along, k n ≤ i n ∧ i n < k n + (W a n).length := by
  induction l generalizing j with
  | nil =>
    obtain ⟨n,⟨-,he⟩,hj,hi⟩ := (h.and hi).exists
    have : j n = e n := he
    omega
  | cons a l ih =>
    by_cases hk : ∀ᶠ n in along, i n < j n + (W a n).length
    · exact ⟨a,l,j,h,(hi.and hk).mono fun _ hn => ⟨hn.1.1,hn.2⟩⟩
    apply ih h.tail
    filter_upwards [hi,Ultrafilter.eventually_not.mpr hk] with n hn hn'
    exact ⟨le_of_not_gt hn',hn.2⟩

private theorem first_long (T : Tiles d W D M) (h : Segment d W j e l) :
    Negligible (fun n => (expand W l n).length) ∨
    ∃ (a : A) (l' : List A) (s : ℕ → ℕ), Negligible s ∧
      Segment d W (fun n => j n + s n) e (a::l') ∧
      ∀ᶠ n in along, D*n ≤ (W a n).length := by
  induction l generalizing j with
  | nil => exact .inl Negligible.zero
  | cons a l ih =>
    rcases T.split a with ha | ha
    · right
      exact ⟨a,l,fun _ => 0,Negligible.zero,by simpa using h,ha⟩
    rcases ih h.tail with ht | ⟨b,l',s,hs,hb,hl⟩
    · left
      simpa only [expand_cons,List.length_append] using ha.add ht
    · right
      exact ⟨b,l',fun n => (W a n).length + s n,ha.add hs,
        by simpa only [Nat.add_assoc] using hb,hl⟩

theorem Tiles.nearby (T : Tiles d W D M) {H : ℕ}
    (hi : ∀ᶠ n in along, i n ≤ H*n) (L : ℕ) :
    ∃ (b a : A) (l : List A) (j k e : ℕ → ℕ),
      Segment d W k e (a::l) ∧
      ∀ᶠ n in along, L*n ≤ e n ∧ D*n ≤ (W a n).length ∧
        Spells d (j n) (W b n) ∧ j n ≤ i n ∧ i n < j n + (W b n).length ∧
        j n + (W b n).length ≤ k n ∧ k n < j n + (W b n).length + n := by
  obtain ⟨u,hu⟩ := T.cover (L+H+M+1)
  let e (n : ℕ) := (expand W u n).length
  have he : ∀ᶠ n in along, L*n + H*n + M*n + n ≤ e n := by
    filter_upwards [hu] with n hn
    simpa only [add_mul,one_mul] using hn.1
  have hs : Segment d W 0 e u := hu.mono fun _ hn => ⟨hn.2,zero_add _⟩
  obtain ⟨b,l,j,hb,hj⟩ := locate hs (i := i) (by
    filter_upwards [hi,he,(eventually_gt_atTop 0).filter_mono along_le] with n hi' he' hn
    exact ⟨Nat.zero_le _,by omega⟩)
  rcases first_long T hb.tail with hshort | ⟨a,l',s,hsmall,ha,hl⟩
  · obtain ⟨n,hn,hn',hn'',hu,hj',hb'⟩ := (hshort.lt.and (hi.and
      (he.and (T.bound.and (hj.and hb.tail))))).exists
    have := hu b
    have hz := hb'.2
    dsimp only at hz
    omega
  · refine ⟨b,a,l',j,_,e,ha,?_⟩
    filter_upwards [he,hl,hb.head,hj,hsmall.lt] with n he' hn' hw hi' hs'
    exact ⟨by omega,hn',hw,hi'.1,hi'.2,Nat.le_add_right .., Nat.add_lt_add_left hs' _⟩

end TruthMines.PadicDynamics
