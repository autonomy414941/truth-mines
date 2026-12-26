module

public import TruthMines.Results.DeligneEulerSums.RelativeGraph
public import TruthMines.Results.DeligneEulerSums.Kummer
public import TruthMines.Core.NumberTheory.Arith.Local.CycBridge
import TruthMines.Core.NumberTheory.Transcendence.Fields.TopAuto
import TruthMines.Core.NumberTheory.Arith.Local.ModCyc

/-!
# An odd Kummer translation at the prime above two

Conjugation exchanges `1-i` and `1+i`. The ratio of their square roots
is an eighth root of unity on which cyclotomic scaling by five acts
by a sign. Thus a commutator fixes the cyclotomic tower and moves
the square root of `1-i`. We need the parity of this translation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves PadicLogarithms
open TruthMines.Core.NumberTheory.Arith.Local
open MixedTate.Hoffman.Arithmetic IntermediateField
open TruthMines.Results.DeligneEulerSums

def gaussian : IntermediateField ℚ ℂ := ℚ⟮Complex.I⟯

instance : NumberField gaussian := by
  let : FiniteDimensional ℚ gaussian := adjoin.finiteDimensional integral_I
  exact NumberField.of_module_finite ℚ _

theorem mem_gaussian : Complex.I ∈ gaussian := mem_adjoin_simple_self _ _

def iota : qbar := ⟨Complex.I, I_mem⟩

theorem iota_sq : iota ^ 2 = -1 := Subtype.ext Complex.I_sq

theorem bar_iota : bar.val iota = -iota := by
  apply Subtype.ext
  change (galRes barGal iota : ℂ) = -Complex.I
  rw [coe_galRes, bar_apply]
  exact Complex.conj_I

theorem fixes_gaussian (g : GQ) (h : g iota = iota) : g ∈ GK gaussian := by
  obtain ⟨σ,rfl⟩ := galRes_surjective g
  have hI : σ Complex.I = Complex.I := by
    have := congrArg (fun x : qbar => (x : ℂ)) h
    rw [coe_galRes] at this
    exact this
  rw [galRes_mem_GK]
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hI
  | algebraMap => exact σ.commutes _
  | add x y _ _ u v => rw [map_add, u, v]
  | inv x _ u => rw [map_inv₀, u]
  | mul x y _ _ u v => rw [map_mul, u, v]

abbrev GausGal := ↥(GK gaussian)

def char : GausGal →* ℤ_[2] :=
  (Units.coeHom _).comp ((cycQ 2).comp (GK gaussian).subtype)

theorem char_continuous : Continuous char :=
  Units.continuous_val.comp ((continuous_cycQ 2).comp continuous_subtype_val)

private theorem fifth {g : GQ} (hg : (cycQ 2 g).val = 5)
    {x : qbar} (hx : x^8 = 1) : g x = x^5 := by
  have h := cycQ_spec 2 g (n := 3) hx
  rw [hg, map_ofNat] at h
  exact h

theorem five : ∃ g : GausGal, char g = 5 := by
  have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  obtain ⟨s, hs⟩ := cycQ_surjective 2 h.unit
  have h5 : (cycQ 2 s).val = 5 := by rw [hs, h.unit_spec]; norm_num
  have h4 : iota ^ 4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, iota_sq]; norm_num
  refine ⟨⟨s, fixes_gaussian s ?_⟩, h5⟩
  rw [fifth h5, pow_succ, h4, one_mul]
  rw [show 8 = 4*2 by rfl, pow_mul, h4, one_pow]


theorem moving_sqrt {a : qbar} (hp : a ^ 2 = 1 - iota) (ha : a ≠ 0) :
    ∃ s : GausGal, char s = 1 ∧ s.val a ≠ a := by
  obtain ⟨g, h5⟩ := five
  have gi := (mem_GK gaussian).mp g.property iota mem_gaussian
  let c := bar.val
  let b := c a / a
  have hb : c a = b * a := (div_mul_cancel₀ _ ha).symm
  have b2 : b^2 = iota := by
    rw [show b = c a / a from rfl, div_pow, ← map_pow, hp, map_sub, map_one,
      show c iota = -iota from bar_iota, div_eq_iff (hp ▸ pow_ne_zero 2 ha : 1-iota ≠ 0)]
    rw [mul_sub, mul_one, ← sq, iota_sq]
    ring
  have b4 : b^4 = -1 := by rw [show 4 = 2*2 by rfl, pow_mul, b2, iota_sq]
  have gb : g.val b = -b := by
    rw [fifth (g := g.val) h5, pow_succ, b4, neg_one_mul]
    rw [show 8 = 4*2 by rfl, pow_mul, b4]; norm_num
  have ga : g.val a = a ∨ g.val a = -a :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow, hp, map_sub, map_one, gi])
  let s := (g.val * c)⁻¹ * (c * g.val)
  have he : (g.val*c) * s = c*g.val := mul_inv_cancel_left _ _
  have hs : s ∈ GK gaussian := by
    apply fixes_gaussian
    apply (g.val*c).injective
    rw [← AlgEquiv.mul_apply, he]
    simp only [AlgEquiv.mul_apply, gi, show c iota = -iota from bar_iota, map_neg]
  refine ⟨⟨s,hs⟩, ?_, ?_⟩
  · have u := congrArg (cycQ 2) he
    rw [map_mul _ _ s, map_mul _ g.val c, map_mul _ c g.val, mul_comm (cycQ 2 c)] at u
    have e := mul_left_cancel (u.trans (mul_one ((cycQ 2 g.val)*(cycQ 2 c))).symm)
    change (cycQ 2 s).val = 1
    rw [e, Units.val_one]
  · change s a ≠ a
    intro e
    have h : g.val (c a) = c (g.val a) := by
      change (g.val*c) a = (c*g.val) a
      rw [← he, AlgEquiv.mul_apply _ s, e]
    have hn : c a ≠ 0 := (map_ne_zero c).mpr ha
    rw [hb, map_mul, gb] at h
    rcases ga with H | H
    · rw [H, neg_mul, ← hb] at h
      exact hn (neg_eq_self.mp h)
    · rw [H, neg_mul_neg, ← hb, map_neg] at h
      exact hn (neg_eq_self.mp h.symm)

theorem odd_translation {I : Type} (L : LogData gaussian I) (i : I)
    (hi : L.alpha i = 1 - iota) : ∃ s : GausGal, char s = 1 ∧ L.kum 2 s i = 1 := by
  obtain ⟨s,hs,h⟩ := moving_sqrt ((L.root_pow 2 i).trans hi) (L.root_ne_zero _ _)
  have h0 : L.kum 2 s i ≠ 0 := by
    intro e
    apply h
    rw [L.gal_root, e]
    simp
  exact ⟨s,hs,(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ h0⟩

end TruthMines.Results.GaussianPeriods
