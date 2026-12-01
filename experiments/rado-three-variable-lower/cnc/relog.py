"""relog.py OLD NEW: start a new run directory from an old one, keeping the shallow splits (depth below 8)
and the depth-8 cubes that are closed. Depth-8 cubes that hit the conflict limit become open again, so that
a run with a larger limit solves them directly instead of their children."""
import sys, json, os
old, new = sys.argv[1], sys.argv[2]; os.makedirs(new, exist_ok=True); kept = dropped = 0
with open(new + "/log.jsonl", "w") as out:
    for line in open(old + "/log.jsonl"):
        e = json.loads(line); d = len(e["cube"])
        closed = e["ev"] in ("unsat", "dead") or (e["ev"] == "split" and not e["children"])
        if d < 8 or (d == 8 and closed): out.write(line); kept += 1
        else: dropped += 1
print("kept", kept, "dropped", dropped)
