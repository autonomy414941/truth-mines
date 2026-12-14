-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with Tensor/Dual/TransferSpec and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Spec
public import TruthMines.Core.NumberTheory.Transcendence.Shared.ZariskiCurve
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import TruthMines.Core.NumberTheory.Arith.Often
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Price.Sums
import TruthMines.Core.NumberTheory.Transcendence.Fields.TopAuto

/-!
## One-step transfer criterion

This criterion is designed in particular for the arithmetic transfer
in paper 4, in a direct archimedean-reference version.

A model belongs to a moderately priced packet (Zariski closure of a family
of atoms). On a positive proportion of conjugates it admits a close
approximation from a discounted packet.

Models have bounded arithmetic height, and we are then allowed to take
**Zariski closure** of this whole construction at the reference embedding.
Still we cannot come too close to the actual shared-label tensor.
The proof uses the high-multiplicity obstruction from `Spec`.

The affine height uses natural logs; precision, atom size bounds and
tensor prices use bits.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual

variable {X : Type}

/-- Packet: Zariski closure of atoms in the complex format. -/
def packet (L : Layout Plane X) (B p : ℝ) : Set (X → ℂ) :=
  zcl {U | ∃ a : X → qbar, Atom (TP L) B p a ∧ (fun x => (a x : ℂ)) = U}

/-- Model saving price at many conjugates. -/
structure Saving (L : Layout Plane X) (B crude cheap H δ Q : ℝ) (T : X → qbar) : Prop where
  packet_mem : (fun x => (T x : ℂ)) ∈ packet L B crude
  height : Arith.affineHeight T ≤ H
  close : Arith.Often δ fun σ => ∃ U ∈ packet L B cheap,
    ∀ x, ‖(σ (T x) : ℂ) - U x‖ ≤ (2 : ℝ)^(-Q)

/-- Transfer obstruction, assembly node. -/
class Transfer : Prop where
  obstruction {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
      (hY : IsTarget L Y w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 1000 ≤ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hg' : g ≤ 1) (hd : 1000 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T, TP L T (w + h))
      (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
      (hrate : 10^4 * √θ * d ≤ g)
      {H δ Q P : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
      (hsaving : 10^10 * B * h/g + 10^4 * H ≤ δ * Q * θ)
      (href : 10^10 * B * h/g ≤ P * θ)
      {U : X → ℂ}
      (hU : U ∈ zcl {V | ∃ T, Saving L B (w+d) (w-g) H δ Q T ∧
        (fun x => (T x : ℂ)) = V})
      (hclose : ∀ x, ‖Y x - U x‖ ≤ (2 : ℝ)^(-P)) :
    False

end TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual

end
end

/-!
# Working with packets

Packets have the basic properties of a complex price bound: they are
closed under arbitrary scalar multiplication, have addition rules, are
Zariski closed and Galois invariant. Besides direct inclusion of atoms,
a key introduction rule is interpolation on a grid of roots of unity
(`mem_packet_of_grid`).
-/

public section

namespace TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual
open MvPolynomial

variable {I : Type} {L : Layout Plane I} {B B' p p' w : ℝ}
    {U V : I → ℂ} {T : I → qbar}

theorem Atom.mem_packet (h : Atom (TP L) B p T) :
    (fun i => (T i : ℂ)) ∈ packet L B p :=
  subset_zcl _ ⟨T, h, rfl⟩

theorem Atom.mono (h : Atom (TP L) B p T) (hB : B ≤ B') (hp : p ≤ p') :
    Atom (TP L) B' p' T where
  integral := h.integral
  house σ i := (h.house σ i).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  cheap σ := (h.cheap σ).mono hp

theorem packet_mono (hB : B ≤ B') (hp : p ≤ p') :
    packet L B p ⊆ packet L B' p' :=
  zcl_mono fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono hB hp, e⟩

@[simp] theorem zcl_packet (L : Layout Plane I) (B p : ℝ) :
    zcl (packet L B p) = packet L B p := zcl_idem _

theorem isClosed_packet (L : Layout Plane I) (B p : ℝ) :
    IsClosed (packet L B p) := isClosed_zcl _

/-- Interpolate from atoms on the roots-of-unity grid. -/
theorem mem_packet_of_grid {J : Type*} (P : I → MvPolynomial J qbar)
    (h : ∀ x : J → qbar, (∀ j, IsOfFinOrder (x j)) → Atom (TP L) B p (eval x ∘ P))
    (y : J → ℂ) :
    (eval₂Hom qbar.val.toRingHom y ∘ P) ∈ packet L B p := by
  unfold packet
  refine mem_zcl_of_map_grid _ P _ (fun _ => infinite_roots qbar) ?_ y
  exact fun x hx => ⟨_, h x hx, rfl⟩

theorem eval_mem_packet {J : Type} {M : Layout Plane J}
    (h : U ∈ packet L B p)
    (P : J → MvPolynomial I ℂ)
    (hf : ∀ a, Atom (TP L) B p a →
      (eval (fun i => (a i : ℂ)) ∘ P) ∈ packet M B' p') :
    (eval U ∘ P) ∈ packet M B' p' := by
  rw [← zcl_packet]
  unfold packet at h
  refine mapsTo_zcl_of_polynomial P ?_ h
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha

variable [Finite I] in
theorem Atom.smul_root (h : Atom (TP L) B p T)
    {r : qbar} (hr : IsOfFinOrder r) : Atom (TP L) B p (r • T) where
  integral i := (isIntegral_root hr).mul (h.integral i)
  house σ i := by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul,
      (show IsOfFinOrder (σ r) from σ.toMonoidHom.isOfFinOrder hr).norm_eq_one, one_mul]
    exact h.house σ i
  cheap σ := ((h.cheap σ).smul (σ r)).congr fun _ => (map_mul ..).symm

theorem smul_mem_packet [Finite I] (h : U ∈ packet L B p) (s : ℂ) :
    s • U ∈ packet L B p := by
  let P (i : I) : MvPolynomial I ℂ := C s * X i
  have eq (Z : I → ℂ) : eval Z ∘ P = s • Z := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h P fun a ha => ?_
  rw [eq]
  let Q (i : I) : MvPolynomial Unit qbar := X () * C (a i)
  have hatom (x : Unit → qbar) (hx : ∀ j, IsOfFinOrder (x j)) :
      Atom (TP L) B p (eval x ∘ Q) := by
    simpa [Q, Function.comp_def, Pi.smul_def] using ha.smul_root (hx ())
  simpa [Q, Function.comp_def, Pi.smul_def] using mem_packet_of_grid Q hatom (fun _ => s)

theorem Atom.add [Finite I] {T' : I → qbar}
    (h : Atom (TP L) B p T) (h' : Atom (TP L) B p' T') (hw : Width L.supp w) :
    Atom (TP L) (B+1) (max p p' + w) (T + T') where
  integral i := (h.integral i).add (h'.integral i)
  house σ i := by
    rw [Pi.add_apply, map_add, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), mul_two]
    exact (norm_add_le ..).trans (add_le_add (h.house σ i) (h'.house σ i))
  cheap σ := ((h.cheap σ).add (h'.cheap σ) hw).congr fun _ => (map_add ..).symm

theorem add_mem_packet [Finite I] (h : U ∈ packet L B p) (h' : V ∈ packet L B p')
    (hw : Width L.supp w) :
    U + V ∈ packet L (B+1) (max p p' + w) := by
  let P (A : I → ℂ) (i : I) : MvPolynomial I ℂ := X i + C (A i)
  have eq (Z A : I → ℂ) : eval Z ∘ P A = Z + A := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h _ fun a ha => ?_
  rw [eq, add_comm _ V, ← eq]
  refine eval_mem_packet h' _ fun b hb => ?_
  rw [eq, add_comm (fun i => (b i : ℂ))]
  exact (ha.add hb hw).mem_packet

theorem Atom.galois (h : Atom (TP L) B p T) (σ : GQ) :
    Atom (TP L) B p (σ ∘ T) where
  integral i := (h.integral i).map σ
  house τ := h.house (τ.comp σ.toAlgHom.toRingHom)
  cheap τ := h.cheap (τ.comp σ.toAlgHom.toRingHom)

theorem auto_mem_packet (h : U ∈ packet L B p) (τ : Gal(ℂ/ℚ)) :
    τ ∘ U ∈ packet L B p := by
  intro f hf
  let φ := τ.symm.toAlgHom.toRingHom
  have iff (V : I → ℂ) :
      eval V (map φ f) = 0 ↔ eval (τ ∘ V) f = 0 := by
    have hφ : φ ∘ (τ ∘ V) = V := funext fun _ => τ.symm_apply_apply _
    have e := map_eval φ (τ ∘ V) f
    rw [hφ] at e
    rw [← e, map_eq_zero]
  rw [← iff]
  apply h
  rintro _ ⟨a, ha, rfl⟩
  rw [iff]
  exact hf _ ⟨_, ha.galois (galRes τ), funext fun _ => coe_galRes τ _⟩

theorem galois_mem_packet (h : (fun i => (T i : ℂ)) ∈ packet L B p) (σ : GQ) :
    (fun i => (σ (T i) : ℂ)) ∈ packet L B p := by
  obtain ⟨τ, e⟩ := Fields.exists_extend_qbar σ
  simpa only [Function.comp_def, e] using auto_mem_packet h τ

end TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual
