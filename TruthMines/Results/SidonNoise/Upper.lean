module

public import TruthMines.Results.SidonNoise.Large
public import TruthMines.Results.SidonNoise.LongProfiles

/-!
# Joining the larger dilations to the unbounded range
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open Profiles

private theorem link57 : Tail (unit 186115 * 15) :=
  bridge f17 f13 15 17 283.137 (by norm_num [unit, Fits, Below]) unbounded_tail

private theorem link56 : Tail (unit 241374 * 11) :=
  bridge f15 f17 11 15 273.1232 (by norm_num [unit, Fits, Below]) link57

private theorem link55 : Tail (unit 204982 * 12) :=
  bridge f14 f15 12 11 254.8847 (by norm_num [unit, Fits, Below]) link56

private theorem link54 : Tail (unit 168216 * 14) :=
  bridge f13 f14 14 12 239.686 (by norm_num [unit, Fits, Below]) link55

private theorem link53 : Tail (unit 186115 * 12) :=
  bridge f17 f13 12 14 229.7748 (by norm_num [unit, Fits, Below]) link54

private theorem link52 : Tail (unit 241374 * 9) :=
  bridge f15 f17 9 12 220.9737 (by norm_num [unit, Fits, Below]) link53

private theorem link51 : Tail (unit 186115 * 11) :=
  bridge f17 f15 11 9 210.0342 (by norm_num [unit, Fits, Below]) link52

private theorem link50 : Tail (unit 241374 * 8) :=
  bridge f15 f17 8 11 199.4223 (by norm_num [unit, Fits, Below]) link51

private theorem link49 : Tail (unit 130841 * 14) :=
  bridge f12 f15 14 8 184.9627 (by norm_num [unit, Fits, Below]) link50

private theorem link48 : Tail (unit 149658 * 12) :=
  bridge f16 f12 12 14 182.7207 (by norm_num [unit, Fits, Below]) link49

private theorem link47 : Tail (unit 241374 * 7) :=
  bridge f15 f16 7 12 175.6753 (by norm_num [unit, Fits, Below]) link48

private theorem link46 : Tail (unit 204982 * 8) :=
  bridge f14 f15 8 7 166.0654 (by norm_num [unit, Fits, Below]) link47

private theorem link45 : Tail (unit 130841 * 12) :=
  bridge f12 f14 12 8 158.3363 (by norm_num [unit, Fits, Below]) link46

private theorem link44 : Tail (unit 168216 * 9) :=
  bridge f13 f12 9 12 155.6422 (by norm_num [unit, Fits, Below]) link45

private theorem link43 : Tail (unit 204982 * 7) :=
  bridge f14 f13 7 9 147.8339 (by norm_num [unit, Fits, Below]) link44

private theorem link42 : Tail (unit 168216 * 8) :=
  bridge f13 f14 8 7 138.4387 (by norm_num [unit, Fits, Below]) link43

private theorem link41 : Tail (unit 186115 * 7) :=
  bridge f17 f13 7 8 132.6268 (by norm_num [unit, Fits, Below]) link42

private theorem link40 : Tail (unit 241374 * 5) :=
  bridge f15 f17 5 7 125.7283 (by norm_num [unit, Fits, Below]) link41

theorem upper_range : Tail (unit 186115 * 6) :=
  bridge f17 f15 6 5 115.6639 (by norm_num [unit, Fits, Below]) link40

end TruthMines.Results.SidonNoise
