module

public import TruthMines.Results.StrictStability.Spectrum
public import TruthMines.Results.StrictStability.Windows

/-! Filtering the Taylor series and identifying the four surviving terms. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def point (s : ℝ) (e : Sample) : ℂ := (s:ℂ)/2 * inc e.2

def cubic (p : Jet) := -(p.a3 : ℝ) / 13440
def quartic (p : Jet) := (p.a4 : ℝ) / 26880
def sextic (p : Jet) := -(p.a6 : ℝ) / 107520
def octic (p : Jet) := (p.a8 : ℝ) / 430080

def jetPoly (s : ℝ) (p : Jet) :=
  cubic p * s^3 + quartic p * s^4 + sextic p * s^6 + octic p * s^8

private def filtered (u : ℂ) (p : Jet) : ℂ :=
  p.a1*u + p.a2*u^2 - p.a3*u^3 + p.a4*u^4 - p.a6*u^6 + p.a8*u^8

private theorem ev_filtered (u : ℂ) (p : Jet) (hp : p.a0 = 0)
    (Z : Multiset AC) (c : ℂ)
    (hm : ∀ i : ℕ, 0 < i → i ≤ 8 → moment i Z = c * mult i) :
    (Z.map (fun x => p.ev (u * inc x))).sum = c * filtered u p := by
  have hh (i : ℕ) (h : 0 < i) (h' : i ≤ 8) :
      (Z.map (fun x => inc x ^ i)).sum = c * mult i := hm i h h'
  have he : (Z.map (fun x => inc x)).sum = c * mult 1 := by
    simpa only [pow_one] using hh 1 (by decide) (by decide)
  simp only [Jet.ev,hp,Int.cast_zero,zero_add,mul_pow,Multiset.sum_map_add,
    Multiset.sum_map_mul_left, he,
    hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),hh 4 (by decide) (by decide),
    hh 5 (by decide) (by decide),hh 6 (by decide) (by decide),hh 7 (by decide) (by decide),
    hh 8 (by decide) (by decide)]
  norm_num [mult,filtered]
  ring

@[simp] theorem local_zero (K : ℤ) (a : Bool) (w : Word) :
    (Jet.localJet K a w).a0 = 0 := by
  have hh (p : Jet) (hp : p.a0 = 1) : p.lg.a0 = 0 := by
    change (1 + (-1) * p.a0) * _ = 0
    rw [hp]
    simp
  change (Jet.diag K).lg.a0 + -2 * (Jet.den K a (Jet.ratio K w)).lg.a0 = 0
  rw [hh _ rfl,hh _ (den_zero _ _ _)]
  simp

private theorem sum_filtered (s : ℝ) (a : Bool) (w : Word) :
    (spectrum.map (fun e => (Jet.localJet e.1 a w).ev (point s e))).sum =
      105 * filtered ((s:ℂ)/2) (Jet.mix a w) := by
  have hp (k : ℤ) := ev_filtered ((s:ℂ)/2) _ (local_zero k a w)
    plusSet 105 (fun _ h h' => (moments h h').1)
  have hn := ev_filtered ((s:ℂ)/2) _ (local_zero 2 a w)
    minusSet (-105) (fun _ h h' => by rw [neg_mul]; exact (moments h h').2)
  simp only [spectrum,point,Multiset.map_add,Multiset.map_nsmul,Multiset.map_map,
    Function.comp_def,Multiset.sum_add,Multiset.sum_nsmul,nsmul_eq_mul,hp,hn]
  simp only [filtered,Jet.mix,Jet.add,Jet.scale]
  push_cast
  ring

theorem filter_jets (s : ℝ) (a : Bool) (w : Word) (hw : goodWindow a w) :
    (spectrum.map (fun e => ((Jet.localJet e.1 a w).ev (point s e)).re)).sum =
      176400 * jetPoly s (Jet.mix a w) := by
  have hh := congrArg Complex.reAddGroupHom (sum_filtered s a w)
  rw [map_multiset_sum,Multiset.map_map] at hh
  refine hh.trans ?_
  have h₁ : (Jet.mix a w).a1 = 0 := hw.2.1
  have h₂ : (Jet.mix a w).a2 = 0 := hw.2.2.1
  change (105 * filtered _ _).re = _
  rw [show (105 * filtered ((s:ℂ)/2) (Jet.mix a w)) =
      (↑(176400 * jetPoly s (Jet.mix a w)):ℂ) by
    unfold filtered jetPoly cubic quartic sextic octic
    rw [h₁,h₂]
    push_cast
    ring]
  exact Complex.ofReal_re _

end TruthMines.Results.StrictStability
