"""Verify the complete angular cone."""

import json
from pathlib import Path
from unfolding import load_words
from compact import replay
from cusp import verify_cusp
from controls import controls


def main():
    words = load_words()
    controls(words)
    print("Exact literal reflections and negative controls passed.", flush=True)
    print("Thin phase rectangles:", verify_cusp(words), flush=True)
    trees = json.loads(Path(__file__).with_name("cover.json").read_text())
    print("Finite leaf census:", sorted(replay(words, trees).items()), flush=True)


if __name__ == "__main__":
    main()
