import TruthMines.CubicSurfaces.Substitution

/-! # Generic tuples from a hypothetical excess of rational points -/

open Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace CubicSurfaces

structure Batch (F : Form) (m K l n : ℕ) where
  size : ℕ
  pts : Samples m
  primes : Finset ℕ
  pos : 3 ≤ size
  chart : ∀ i, Chart F (size^K) (pts i)
  card : #primes = n
  good : ∀ p ∈ primes, p.Prime ∧ size^l < p ∧ p ≤ size^(l+1) ∧
    ∀ i, ¬ (p : ℤ) ∣ (label F size K (pts i)).guard ∧ ∀ j,
      (p : ℤ) ∣ (label F size K (pts i)).det (label F size K (pts j))

variable {F : Form} {m K l n : ℕ}

def Batch.coord (w : Batch F m K l n) := params w.size K w.pts

def Few (F : Form) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X^K) x) →
    Set.InjOn (fun x => frame x ℚ) s → #s < 3 * X^stock l n

lemma tuple_exists (h : F.IsHomogeneous 3) (hl : budget n ≤ l)
    (hk : budget n + (K+3) ≤ stock l n) (hn : ¬ Few F K l n)
    (b : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∃ w : Batch F m K l n, b ≤ w.size ∧ eval w.coord p ≠ 0 := by
  obtain ⟨d,hd⟩ := subs_degree p
  have he := (extract h hl hk d).and ((initial K hp).and
    ((eventually_ge_atTop b).and ((eventually_gt_atTop d).and (eventually_ge_atTop 3))))
  obtain ⟨X,hh,hX⟩ := ((not_eventually.mp hn).and_eventually he).exists
  push Not at hh
  obtain ⟨s,hs,hi,hc⟩ := hh
  obtain ⟨h₁,⟨a,ha,ha'⟩,hb,hX',hpos⟩ := hX
  obtain ⟨v,t,hv,hv',hsp,ht,hclose⟩ := h₁ s hs hi hc
  obtain ⟨c,hc,hc',hz⟩ := simultaneous hd ha' hv' hsp hX' univ
  choose u hu hu' using fun i => hz i (mem_univ i)
  let w : Batch F m K l n := ⟨X,u,t,hpos,fun i => hv _ (hu i),ht,by
    intro q hq
    obtain ⟨hq₁,hq₂,hq₃,he⟩ := hclose q hq
    exact ⟨hq₁,hq₂,hq₃,fun i => ⟨(he _ (hu i)).1,fun j => (he _ (hu i)).2 _ (hu j)⟩⟩⟩
  have hw : w.coord = c := by
    funext j
    match j with
    | none => exact (hc.trans ha).symm
    | some (i,k) => exact (hu' i k).symm
  exact ⟨w,hb,hw.symm ▸ hc'⟩

end CubicSurfaces
