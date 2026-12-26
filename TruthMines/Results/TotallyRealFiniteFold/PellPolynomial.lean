module

public import TruthMines.Results.TotallyRealFiniteFold.DoublePell
public import TruthMines.Results.TotallyRealFiniteFold.WindowPolynomial

/-!
# Finite-fold compilation of a pair of Pell tests

Retain the shape condition while projecting out the quotients. It makes
both divisors nonzero, including on inputs away from any realizable
natural number. The height constraint bounds both Pell coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold.FF

open NumberField Real

variable {α : Type*} {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
  {a t f g h : (α → 𝓞 K) → 𝓞 K} {N : ℕ}

theorem shape (hn : Threshold K N) (v : InfinitePlace K) (ha : PolyFn a) :
    FF fun z => Shape N v (a z) := by
  obtain ⟨e, he⟩ := shape_test v hn
  simp only [he]
  apply FF.and <;> apply nonneg <;> fun_prop

theorem solves (ha : PolyFn a) (hf : PolyFn f) :
    FF fun z => ∃ X, Solves (a z) X (f z) := by
  apply FF.ex
  · have hp : PolyFn fun z => (a z ^ 2 - 1) * f z ^ 2 := by fun_prop
    exact FF.eq (((PolyFn.proj _).pow 2).sub (hp.reindex Sum.inl)) (PolyFn.const 1)
  · intro z
    let d := (a z ^ 2 - 1) * f z ^ 2
    apply (finite_bounds (fun v => √(ev v (1 + d)))).subset
    intro X hX v
    exact Real.abs_le_sqrt (le_of_eq (by rw [← map_pow, sub_eq_iff_eq_add.mp
      (show X ^ 2 - d = 1 from hX)]))

theorem guarded_link {p : (α → 𝓞 K) → Prop} (hp : FF p)
    (ha : PolyFn a) (ht : PolyFn t) (hf : PolyFn f) (hn : ∀ z, p z → a z ≠ 1) :
    FF fun z => p z ∧ Link (a z) (t z) (f z) := by
  have hh : FF fun z => ∃ u, p z ∧ f z - t z = (a z - 1) * u := by
    apply FF.ex
    · exact FF.and (hp.comp (f := fun z => z ∘ Sum.inl) (fun i => PolyFn.proj _))
        (FF.eq ((hf.sub ht).reindex Sum.inl)
          (((ha.sub (PolyFn.const 1)).reindex Sum.inl).mul (PolyFn.proj _)))
    · intro z
      apply Set.Subsingleton.finite
      intro x hx y hy
      exact mul_left_cancel₀ (sub_ne_zero.mpr (hn z hx.1)) (hx.2.symm.trans hy.2)
  apply (hh.and (solves ha hf)).congr
  exact fun z => ⟨fun ⟨⟨u, h, he⟩, hs⟩ => ⟨h, hs, u, he⟩,
    fun ⟨h, hs, u, he⟩ => ⟨⟨u, h, he⟩, hs⟩⟩

lemma ratio (q : ℕ) (ha : PolyFn a) (hf : PolyFn f) (hg : PolyFn g) :
    FF fun z => ∀ w, Ratio q (ev w (a z)) (ev w (f z) ^ 2) (ev w (g z) ^ 2) := by
  have hp : PolyFn fun z => a z ^ 2 * (1 + f z ^ 2) ^ q := by fun_prop
  have hr : PolyFn fun z => (5 * (1 + g z ^ 2)) ^ q := by fun_prop
  simpa only [Ratio, map_mul, map_one, map_add, map_pow, map_ofNat] using below hp hr

private lemma ne_one {v : InfinitePlace K} {b : 𝓞 K} (hb : Tall v b) : b ≠ 1 := by
  have h := hb.large
  rintro rfl
  rw [map_one] at h
  norm_num at h

theorem double_pell (q : ℕ) (hn : Threshold K N) (v : InfinitePlace K)
    (ha : PolyFn a) (ht : PolyFn t) (hh : PolyFn h) :
    FF fun z => Shape N v (a z) ∧ DoublePell q (a z) (t z) (h z) := by
  let p := fun z F G => (Shape N v (a z) ∧ Link (a z) (t z) F) ∧
    (Shape N v (a z) ∧ Link (4 * a z) (t z) G) ∧
    ∀ w, ev w F ^ 2 ≤ ev w (h z) ∧ ev w G ^ 2 ≤ ev w (h z) ∧
      Ratio q (ev w (a z)) (ev w F ^ 2) (ev w G ^ 2)
  have he : FF fun z => ∃ F G, p z F G := by
    apply ex_pair
    · have ha' := ha.reindex (Sum.inl (β := Fin 2))
      have ht' := ht.reindex (Sum.inl (β := Fin 2))
      have hh' := hh.reindex (Sum.inl (β := Fin 2))
      have hp := shape hn v ha'
      have hf : PolyFn fun z : α ⊕ Fin 2 → 𝓞 K => z (.inr 0) := PolyFn.proj _
      have hg : PolyFn fun z : α ⊕ Fin 2 → 𝓞 K => z (.inr 1) := PolyFn.proj _
      refine FF.and (guarded_link hp ha' ht' hf (fun _ hz => ne_one (hz.tall hn)))
        (FF.and (guarded_link hp ((PolyFn.const 4).mul ha') ht' hg
          (fun _ hz => ne_one (hz.quadruple hn))) ?_)
      simpa only [forall_and, map_pow] using (below (hf.pow 2) hh').and
        ((below (hg.pow 2) hh').and (ratio q ha' hf hg))
    · intro z
      refine ⟨fun v => ev v (h z) + ev v (h z), fun F G hFG w => ?_⟩
      rw [sqSize_eq]
      exact add_le_add (hFG.2.2 w).1 (hFG.2.2 w).2.1
  apply he.congr
  intro z
  constructor
  · rintro ⟨F, G, ⟨hs, hF⟩, ⟨_, hG⟩, hu⟩
    exact ⟨hs, F, G, hF, hG, hu⟩
  · rintro ⟨hs, F, G, hF, hG, hu⟩
    exact ⟨F, G, ⟨hs, hF⟩, ⟨hs, hG⟩, hu⟩

end TruthMines.Results.TotallyRealFiniteFold.FF
