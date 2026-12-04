"""Write the certificates that verify.py checks: every two-parameter class on at most 8 points, every STRIDE-th
two-parameter class on more points (in the order of the input), and the classes given as extra steps.
Usage: sample_certificates.py CLASSES_JSONL STRIDE OUT_JSONL [EXTRA_STEPS_JSONL]"""
import json
import sys

from classify_two_parameters import certificate


def main():
    items = [json.loads(l) for l in open(sys.argv[1])]
    items = [it for it in items if it.get("params") == 2]
    stride = int(sys.argv[2])
    chosen = [it["steps"] for it in items if len(it["steps"]) <= 4]
    chosen += [it["steps"] for k, it in enumerate(items) if len(it["steps"]) > 4 and k % stride == 0]
    if len(sys.argv) > 4:
        chosen += [json.loads(l)["steps"] for l in open(sys.argv[4])]
    with open(sys.argv[3], "w") as out:
        for steps in chosen:
            out.write(json.dumps(certificate(steps)) + "\n")
    print(len(chosen), "certificates")


if __name__ == "__main__":
    main()
