module

public import TruthMines.Results.BernoulliEndpoint.Spectrum

/-!
# Representing a sum of arbitrary finite supports by translated subset sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype K]

omit [AddCommGroup G] in
lemma reference (e : G → AddChar K ℂ) (p : Law K) (q : Law G)
    {δ : ℝ} (hd : 0 < δ) (hf : q.Floor δ) :
    ∃ a : G, ∑ b ∈ q.s, energy p (e b - e a) ≤ 4 / δ * p.E (variance e q) := by
  let c (a : G) := q.E fun b ↦ energy p (e b - e a)
  have he : q.E c = 4 * p.E (variance e q) := by
    have hc (a) : c a = p.E fun x ↦ q.E fun b ↦ err (e b - e a) x ^ 2 :=
      q.commute p _
    rw [q.congr (fun a _ ↦ hc a)]
    rw [Law.commute]
    simp only [variance_eq, Law.mul]
  obtain ⟨a,ha,hm⟩ := exists_min_image q.s c q.nonempty
  refine ⟨a,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm, ← he]
  calc
    _ ≤ c a := by
      rw [mul_sum]
      exact sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hf b hb) (energy_nn ..)
    _ ≤ q.E c := le_trans (q.const (c a)).symm.le (q.mono hm)

/-- Each support value is a translate of a subset sum of characters.
The second condition bounds the total phase energy of the generators. -/
def Spans (p : Law K) (e : G → AddChar K ℂ) (s : Finset G) (d : ℝ) : Prop :=
  ∃ (I : Type) (S : Finset I) (χ : I → AddChar K ℂ) (t : AddChar K ℂ),
    (∀ x ∈ s, ∃ A ⊆ S, e x = t + label χ A) ∧ (∑ i ∈ S, energy p (χ i)) ≤ d

lemma span_sum (e : G → AddChar K ℂ) (p : Law K) (ps : List (Law G))
    {δ : ℝ} (hd : 0 < δ) (hf : ∀ q ∈ ps, q.Floor δ) (hc : Compatible e ps) :
    Spans p e (Law.roll ps).s (4 / δ * p.E (potential e ps)) := by
  induction ps with
  | nil =>
    refine ⟨G,∅,e,e 0,?_,?_⟩
    · simp [Law.roll, Law.unit, label]
    · simp [potential]
  | cons q qs ih =>
    obtain ⟨a,ha⟩ := reference e p q hd (hf q (by simp))
    obtain ⟨I,S,χ,t,ht,hb⟩ := ih (fun r hr ↦ hf r (by simp [hr])) hc.2
    let ψ := Sum.elim (fun b ↦ e b - e a) χ
    refine ⟨G ⊕ I, q.s.disjSum S, ψ, e a + t, ?_, ?_⟩
    · intro x hx
      rw [Law.roll] at hx
      obtain ⟨⟨b,y⟩,hby,rfl⟩ := mem_image.mp hx
      have hy : y ∈ (Law.roll qs).s := (mem_product.mp hby).2
      have hq : b ∈ q.s := (mem_product.mp hby).1
      obtain ⟨A,hA,h⟩ := ht y hy
      refine ⟨({b} : Finset G).disjSum A, disjSum_mono (singleton_subset_iff.mpr hq) hA, ?_⟩
      change e (b+y) = _
      rw [hc.1 b hq y hy, h]
      simp only [label, sum_disjSum, ψ, Sum.elim_inl, Sum.elim_inr, sum_singleton]
      abel
    · rw [sum_disjSum, potential, Law.add, mul_add]
      exact add_le_add ha hb

omit [AddCommGroup G] in
lemma Spans.bound {p : Law K} {e : G → AddChar K ℂ} {s : Finset G} {d : ℝ}
    (h : Spans p e s d) (hn : s.Nonempty) (hi : Set.InjOn e s) :
    log s.card ≤ 512 * gap p + 64 * d := by
  obtain ⟨I,S,χ,t,ht,hb⟩ := h
  let V := S.powerset.image (label χ)
  have hv : V.Nonempty := (powerset_nonempty S).image _
  obtain ⟨U,hu,hj,he⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := label χ) (S.powerset : Set (Finset I)) V (by
      unfold V; rw [coe_image]; exact Set.surjOn_image _ _)
  have hn' : U.Nonempty := image_nonempty.mp (he.symm ▸ hv)
  have ha := support_bound p χ S U hu hj hn'
  rw [← card_image_of_injOn hj, he] at ha
  have hc : s.card ≤ V.card := by
    refine card_le_card_of_injOn (fun x ↦ e x - t) ?_ ?_
    · intro x hx
      obtain ⟨A,hA,hx'⟩ := ht x hx
      exact mem_image.mpr ⟨A,mem_powerset.mpr hA,by dsimp only; rw [hx']; abel⟩
    · exact fun x hx y hy hxy ↦ hi hx hy (sub_left_inj.mp hxy)
  refine (log_le_log ?_ (Nat.cast_le.mpr hc)).trans (by linarith)
  exact_mod_cast card_pos.mpr hn

end TruthMines.Results.BernoulliEndpoint
