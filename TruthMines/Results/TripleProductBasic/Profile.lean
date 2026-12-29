/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BallTransform
public import TruthMines.Results.TripleProductBasic.Cancellation
public import TruthMines.Results.TripleProductBasic.RayCutoff

/-!
# From rays and anchors to a finite Fourier profile
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical

/-!
## Canonical representatives for scalar orders

Clamp the first tensor cell so the representative stores either a
single initial term or the start of the ray. The starting order may
precede the first dominant Whittaker weight.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

namespace Raw

variable (s : Raw)

@[expose] public def root : Raw := s.reset (min (s.1.tri 0) (s.E - s.start))
@[expose] public def pos : ℤ := s.1.n - (s.root.shift : ℤ)

public lemma root_degree : s.root.1.n = min s.1.n (max s.E s.start) := by
  rw [root,reset_n]
  have := s.n_eq
  omega

public lemma root_match : s.root.Match s.pos s := by
  refine ⟨?_,?_⟩
  · rw [root,reset_reset]
  · unfold pos
    omega

public lemma root_early : s.root.early ↔ s.early := by
  rw [early,early,s.root_match.E,s.root_degree]
  omega

public lemma root_eq (he : s.early) : s.root = s := by
  refine ext_center _ s.root_match.frame ?_
  rw [root_degree]
  unfold early at he
  omega

public lemma root_anchor (ho : s.ordered) (hf : s.fits) : s.root.anchor := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [root,reset_lower]
    exact s.lower_of_ordered ho
  · rw [root,reset_fits]
    exact hf
  · intro he
    rwa [s.root_eq (s.root_early.mp he)]
  · rw [s.root_match.E,s.root_match.start,s.root_degree]
    exact min_le_right _ _

public lemma root_emits (ho : s.ordered) (hf : s.fits) : s.root.emits s.pos := by
  have ha := s.root_anchor ho hf
  have hd := (s.root_match.dominance ha.1).mpr ho
  rw [emits]
  split
  next h =>
    unfold pos
    rw [s.root_eq (s.root_early.mp h)]
  next h =>
    rw [guard_iff ha h]
    have h₁ := s.root_degree
    have h₂ := s.root.stable h
    have h₃ := s.root_match.E
    have h₄ := mt s.root_early.mpr h
    unfold early at h₄
    have h₅ := s.root_match.degree
    exact ⟨by omega,by omega,hd⟩

variable {s} {r : Raw} {p : ℤ}

public lemma Match.unique (hm : r.Match p s) (ha : r.anchor) (hp : r.emits p) :
    s.root = r ∧ s.pos = p := by
  suffices he : s.root = r by
    refine ⟨he,?_⟩
    rw [pos,he,hm.degree]
    omega
  apply ext_center _ (s.root_match.frame.trans hm.frame.symm)
  have hn := hm.degree
  have hh := ha.2
  rw [hm.E,hm.start] at hh
  rw [root_degree]
  unfold emits at hp
  split at hp
  next => omega
  next he =>
    have hl := ((guard_iff ha he).mp hp).2.1
    unfold early at he
    have := hm.E
    have := hm.start
    have := r.start_le_n
    omega

public lemma output (ha : r.anchor) (hp : r.emits p) :
    ∃ s, r.Match p s ∧ s.ordered ∧ s.fits := by
  have hb := emits_start ha hp
  have hl := r.start_le_n
  let d := (p + r.shift - r.start).toNat
  have hm : r.Match p (r.reset d) := by
    refine ⟨(r.reset_reset d 0).symm,?_⟩
    rw [reset_n]
    unfold d
    omega
  exact ⟨_,hm,(hm.dominance ha.1).mp (emits_dominant ha hp),hm.fits ha.1.fit⟩

end Raw

end

/-!
## Physical summands

The initial levels couple the three lower-row variables to the
last coordinate. On a ray it suffices to enlarge the additive boxes.
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def box (J : Orders) : Set (Triple v) :=
  Set.univ.pi fun i => (lattice v (J i) : Set (LocalField v))

public lemma mem_box (J : Orders) (y : Triple v) :
    y ∈ box v J ↔ ∀ i, ‖y i‖ ≤ v.step ^ J i := by
  simp [box,mem_lattice_iff]

public lemma box_measurable (J : Orders) : MeasurableSet (box v J) :=
  MeasurableSet.univ_pi fun _ => lattice_measurable v _

namespace Raw

variable (r : Raw)

@[expose] public def modulator (A : Weights) : ℂ :=
  parity r.2 * ∏ i, (A.standard i ^ r.1.k i * A.rankin i ^ r.1.l i)

@[expose] public def amplitude (A : Weights) : ℂ :=
  r.modulator A * (rootQ v : ℂ) ^ r.shift *
    ∏ i, q v ^ ((r.point.a i : ℤ) + 2 * r.point.b i - r.J i)

@[expose] public def level : ℤ := r.1.n - (r.shift : ℤ)

@[expose] public def shapeFunction (w : Angles v) (y : Triple v) (d : LocalField v) : ℂ :=
  if r.early then band v r.level (joint v r.point w y d) else disk v 0 d

@[expose] public def profile (A : Weights) (w : Angles v) (y : Triple v)
    (d : LocalField v) : ℂ :=
  if y ∈ box v r.J then r.amplitude v A * r.shapeFunction v w y d else 0

end Raw

end

/-!
## Reassembling the series without a conditional interchange

A contributing pair of an orbital shell and a physical summand
recovers exactly one signed table. Vanishing Schur values and
attenuations are allowed on both sides.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

namespace Good

@[expose] public def data (s : Good) : (Base × ℤ) × Atom :=
  ((s.val.root.point,s.val.pos),⟨s.val.root,s.val.root_anchor s.property.1 s.property.2⟩)

public lemma injective_data : Function.Injective data := by
  intro s t he
  have hp : s.val.pos = t.val.pos := congrArg (fun d => d.1.2) he
  have hr : s.val.root = t.val.root := congrArg (fun d => d.2.val) he
  have hs := s.val.root_match
  have ht := t.val.root_match
  apply Subtype.ext
  apply Raw.ext_center
  · rw [← hs.frame,← ht.frame,hr]
  · have hh := hs.degree
    rw [hp,hr,← ht.degree] at hh
    exact_mod_cast hh

end Good

public theorem reassemble {P : Parameters} {S : ℂ} (A : Weights) (hc : P.cone S)
    (C : ℂ) (f : (Base × ℤ) × Atom → ℂ)
    (hs : ∀ x p (a : Atom), f ((x,p),a) ≠ 0 → x = a.val.point ∧ a.val.emits p)
    (hv : ∀ s : Good, f s.data = P.summand S A s.val * C) :
    HasSum f (P.euler S A * C) := by
  have hh := (good_sum A hc).mul_right C
  refine (hasSum_iff_hasSum_of_ne_zero_bij
    (g := fun s : Good => P.summand S A s.val * C)
    (fun t => Good.data t.val) (Good.injective_data.comp Subtype.val_injective) ?_
    (fun t => hv t.val)).mpr hh
  rintro ⟨⟨x,p⟩,a⟩ hn
  obtain ⟨rfl,hp⟩ := hs x p a hn
  obtain ⟨s,hm,ho,hf⟩ := Raw.output a.property hp
  obtain ⟨hr,he⟩ := hm.unique a.property hp
  let g : Good := ⟨s,ho,hf⟩
  have hd : g.data = ((a.val.point,p),a) :=
    Prod.ext (Prod.ext (congrArg Raw.point hr) he) (Subtype.ext hr)
  have hne : P.summand S A g.val * C ≠ 0 := by
    rw [← hv,hd]
    exact hn
  exact ⟨⟨g,hne⟩,hd⟩

end

/-!
## Balancing the complex arguments

Each unit allocated to the ith column shifts the last order and
moves two powers of the ith fiber argument. The common discrepancy
is exactly the square root of the residue cardinality.
-/

section

open Finset

namespace Raw

variable {P : Parameters} {S : ℂ} {r s : Raw} {p : ℤ}

private lemma one_block (P : Parameters) (S : ℂ) (hr : r.Usable) (i : B) :
    P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i =
      (P.Y i ^ r.1.k i * P.Z S i ^ r.1.l i) *
      (P.Y i ^ r.shift * (P.X / (S * ∏ j, P.Y j)) ^ r.alloc i) := by
  have he : P.Z S i = P.Y i ^ 2 * (P.X / (S * ∏ j, P.Y j)) := by
    unfold Parameters.Z
    ring
  obtain ⟨ht,hκ,_⟩ := r.orders hr i
  have h : P.Y i ^ r.point.κ i * (P.Y i ^ 2) ^ r.alloc i = P.Y i ^ r.1.k i * P.Y i ^ r.shift := by
    rw [← pow_mul,← pow_add,hκ,pow_add]
  rw [ht,pow_add,show P.Z S i ^ r.alloc i =
    (P.Y i ^ 2) ^ r.alloc i * (P.X / (S * ∏ j, P.Y j)) ^ r.alloc i from
      (congrArg (· ^ r.alloc i) he).trans (mul_pow _ _ _),← mul_assoc,← mul_assoc,h]
  ring

private lemma all_blocks (hc : P.cone S) (hs : S ≠ 0) (hr : r.Usable) :
    S ^ r.shift * (∏ i, P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i) =
      P.X ^ r.shift * ∏ i, P.Y i ^ r.1.k i * P.Z S i ^ r.1.l i := by
  simp_rw [one_block P S hr]
  rw [prod_mul_distrib,prod_mul_distrib (f := fun i => P.Y i ^ r.shift),
    prod_pow,prod_pow_eq_pow_sum]
  have hn : S * (∏ j, P.Y j) ≠ 0 :=
    mul_ne_zero hs (prod_ne_zero_iff.mpr fun i _ => hc.2.1 i)
  have he : S ^ r.shift * ((∏ j, P.Y j) ^ r.shift *
      (P.X / (S * ∏ j, P.Y j)) ^ r.shift) = P.X ^ r.shift := by
    rw [← mul_assoc,← mul_pow,← mul_pow,mul_div_cancel₀ _ hn]
  rw [mul_left_comm,show (∑ i, r.alloc i) = r.shift from rfl,he,mul_comm]

public lemma argument (hc : P.cone S) (hs : S ≠ 0) (hr : r.Usable)
    (hm : r.Match p s) (A : Weights) :
    P.X ^ p * (∏ i, P.Y i ^ r.point.κ i * P.Z S i ^ r.point.T i) *
        (r.modulator A * S ^ r.shift) = P.coefficient S A s := by
  have he : P.X ^ p * P.X ^ r.shift = P.X ^ s.1.n := by
    rw [← zpow_natCast,← zpow_add₀ hc.1,← hm.degree,zpow_natCast]
  have hw : r.2 = s.2 := by
    have hf := congrArg Prod.snd hm.frame
    exact hf
  rw [mul_comm (r.modulator A),← mul_assoc,mul_assoc (P.X ^ _),mul_comm _ (S ^ r.shift),
    all_blocks hc hs hr,← mul_assoc,he]
  simp only [modulator,Parameters.coefficient,Parameters.scalar,frequency,Pi.mul_apply,
    hw,hm.k,hm.l,mul_pow,prod_mul_distrib]
  ring

end Raw

end

end TruthMines.Results.TripleProductBasic
