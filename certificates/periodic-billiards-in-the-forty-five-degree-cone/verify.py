"""Verify the complete angular cone."""

import argparse
import json
from pathlib import Path
from unfolding import load_words
from compact import replay
from cusp import verify_cusp
from controls import controls


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify the complete 45-degree angular cone certificate.")
    parser.add_argument("--words", help="path to words.json")
    parser.add_argument("--cover", help="path to cover.json")
    args = parser.parse_args(argv)
    words = load_words(args.words)
    controls(words)
    print("Exact literal reflections and negative controls passed.", flush=True)
    print("Thin phase rectangles:", verify_cusp(words), flush=True)
    cover_path = Path(args.cover) if args.cover is not None else Path(__file__).with_name("cover.json")
    trees = json.loads(cover_path.read_text())
    print("Finite leaf census:", sorted(replay(words, trees).items()), flush=True)


if __name__ == "__main__":
    main()
