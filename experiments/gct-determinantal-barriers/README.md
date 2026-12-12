# GCT Orbit-Closure Blindness and All-Characteristic Kernel-Degree Determinantal Complexity Verifier

Exact zero-float integer polynomial verifier accompanying:
- `TruthMines/PvsNPBarriers/GctDeterminantalBarriers.lean`
- `TruthMines/PvsNPBarriers/GctDeterminantalQuestions.lean`

## Commands

```bash
python3 -B -m unittest discover -s experiments/gct-determinantal-barriers -v
python3 -B -O -m unittest discover -s experiments/gct-determinantal-barriers -v
python3 -B tools/check_records.py experiments/gct-determinantal-barriers TruthMines/PvsNPBarriers/GctDeterminantalQuestions.lean
```
