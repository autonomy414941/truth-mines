module

public import TruthMines.Results.Cobham.Prefixes
public import TruthMines.Core.Combinatorics.Words.RauzyMarking

/-!
# Moving words and the scales of substitution images

A fixed list of tiles suffices for a prefix of any fixed multiple
of the scale. By changing the scale by a constant factor and passing
to a residue class, we can make each non-negligible tile as many
scale lengths long as desired. The list is allowed to depend on
the requested multiple, but the table is fixed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open MahlerPeriods Core.Combinatorics.Words Cobham.Morphism Filter
open scoped Classical

variable {A : Type} {d : ℕ → ℤ} {i j : ℕ} {u w : List ℤ}

def Spells (d : ℕ → ℤ) (i : ℕ) (u : List ℤ) :=
  ∀ k (hk : k < u.length), u[k] = d (i+k)

theorem Spells.left (h : Spells d i (u ++ w)) : Spells d i u := by
  intro k hk
  have hh := h k (by simp; omega)
  rw [List.getElem_append_left hk] at hh
  exact hh

theorem Spells.right (h : Spells d i (u ++ w)) : Spells d (i+u.length) w := by
  intro k hk
  have hh := h (u.length+k) (by simp [hk])
  rw [List.getElem_append_right (Nat.le_add_right ..)] at hh
  simp only [Nat.add_sub_cancel_left] at hh
  rwa [Nat.add_assoc]

theorem Spells.agree (hi : Spells d i u) (hj : Spells d j u)
    {t m : ℕ} (hm : t + m ≤ u.length) :
    block d m (i+t) = block d m (j+t) := by
  funext k
  have hk : t + k.val < u.length := by omega
  change d (i+t+k.val) = d (j+t+k.val)
  rw [Nat.add_assoc,Nat.add_assoc,← hi _ hk,← hj _ hk]

def expand (W : A → ℕ → List ℤ) (l : List A) (n : ℕ) :=
  l.flatMap (fun b => W b n)

@[simp] theorem expand_cons (W : A → ℕ → List ℤ) (b : A) (l : List A) (n : ℕ) :
    expand W (b::l) n = W b n ++ expand W l n := rfl

def Negligible [Sampling] (s : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in along, k * s n < n

structure Tiles [Sampling] (d : ℕ → ℤ) (W : A → ℕ → List ℤ) (D M : ℕ) : Prop where
  bound : ∀ᶠ n in along, ∀ a, (W a n).length ≤ M*n
  split : ∀ a, (∀ᶠ n in along, D*n ≤ (W a n).length) ∨
    Negligible (fun n => (W a n).length)
  cover : ∀ L : ℕ, ∃ l : List A, ∀ᶠ n in along,
    L*n ≤ (expand W l n).length ∧ Spells d 0 (expand W l n)

private theorem shrink [base : Sampling] (N : ℕ) (hN : 0 < N) :
    ∃ (c : ℕ) (s : Sampling), ∀ P : ℕ → Prop, (∀ᶠ n in @along base, P n) →
      ∀ᶠ k in @along s, P (c + N*k) := by
  let f (n : ℕ) := n / N
  have hf : Tendsto f along atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(eventually_ge_atTop (k*N)).filter_mono along_le] with n hn
    exact (Nat.le_div_iff_mul_le hN).mpr hn
  have h : ∀ᶠ n in along, ∃ c ∈ Set.Iio N, c + N * f n = n :=
    .of_forall fun n => ⟨n % N,Nat.mod_lt _ hN,Nat.mod_add_div n N⟩
  obtain ⟨c,-,hc⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio N)).mp h
  refine ⟨c,⟨Sampling.filter.map f,by rw [Ultrafilter.coe_map];exact hf⟩,fun P hp => ?_⟩
  change ∀ᶠ k in (Sampling.filter.map f).toFilter, P (c + N*k)
  rw [Ultrafilter.coe_map,eventually_map]
  filter_upwards [hc,hp] with n he hn
  rwa [he]

private theorem partition [Sampling] [Fintype A] (U : A → ℕ → List A) (D : ℕ) :
    ∃ (N : ℕ), 0 < N ∧ ∀ a, (∃ q : ℕ, 0 < q ∧ q*D ≤ N ∧
      ∀ᶠ n in along, n ≤ q * (U a n).length) ∨ Negligible (fun n => (U a n).length) := by
  have h (a : A) : ∃ q : ℕ, 0 < q ∧
      ((∀ᶠ n in along, n ≤ q * (U a n).length) ∨ Negligible (fun n => (U a n).length)) := by
    by_cases hs : Negligible (fun n => (U a n).length)
    · exact ⟨1,one_pos,.inr hs⟩
    unfold Negligible at hs
    obtain ⟨k,hk⟩ := not_forall.mp hs
    refine ⟨k+1,by omega,.inl ?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hk] with n hn
    rw [Nat.succ_mul]
    omega
  choose q hq hq' using h
  refine ⟨(Finset.univ.sup q)*D + 1,by omega,fun a => ?_⟩
  exact (hq' a).imp_left fun hu => ⟨q a,hq a,(Nat.mul_le_mul_right _
    (Finset.le_sup (f := q) (Finset.mem_univ a))).trans (Nat.le_add_right ..),hu⟩

theorem morphic_tiles [Fintype A] {σ : A → List A} {a : A} {code : A → ℤ}
    (hg : Generates σ a code d) (he : Exponential σ a) (D : ℕ) :
    ∃ (_s : Sampling) (W : A → ℕ → List ℤ) (M : ℕ), Tiles d W D M := by
  let : Sampling := standardSampling
  obtain ⟨U,B,hU,hL⟩ := hg.table he
  obtain ⟨N,hN,hq⟩ := partition U D
  obtain ⟨c,s,hs⟩ := shrink N hN
  let W (b : A) (n : ℕ) := (U b (c + N*n)).map code
  let : Sampling := s
  refine ⟨s,W,B*(c+N+1),?_,fun b => ?_,fun L => ?_⟩
  · filter_upwards [(eventually_gt_atTop 0).filter_mono along_le] with n hn b
    simp only [W,List.length_map]
    refine (hU b _).trans ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [add_mul,add_mul,one_mul]
    have := Nat.le_mul_of_pos_right c hn
    omega
  · rcases hq b with ⟨q,hq₁,hq₂,hq₃⟩ | h
    · left
      filter_upwards [hs _ hq₃] with n hn
      simp only [W,List.length_map]
      apply le_of_mul_le_mul_left _ hq₁
      rw [← mul_assoc]
      exact ((Nat.mul_le_mul_right n hq₂).trans (Nat.le_add_left ..)).trans hn
    · right
      intro k
      filter_upwards [hs _ (h ((N+1)*k)),(eventually_gt_atTop c).filter_mono along_le]
        with n hn hn'
      simp only [W,List.length_map]
      by_contra! hle
      have hh := Nat.mul_le_mul_left (N+1) hle
      rw [Nat.succ_mul] at hh
      rw [mul_assoc] at hn
      omega
  · obtain ⟨l,hl⟩ := hL L
    refine ⟨l,.of_forall fun n => ?_⟩
    have hex : expand W l n = (l.flatMap (fun b => U b (c+N*n))).map code := by
      rw [List.map_flatMap]; rfl
    rw [hex, List.length_map]
    refine ⟨(Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left n hN).trans
      (Nat.le_add_left ..))).trans (hl _).1,fun i hi => ?_⟩
    rw [List.getElem_map,Nat.zero_add]
    exact (hl _).2 i _

end TruthMines.PadicDynamics
