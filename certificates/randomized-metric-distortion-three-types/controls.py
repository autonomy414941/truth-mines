"""Small malformed certificates for rejection tests."""
from pathlib import Path
import sys

target = Path(sys.argv[1])
path = Path(__file__).with_name("triangles.txt")
with path.open(encoding="ascii") as source, (target / "missing-products.txt").open(
    "w", encoding="ascii"
) as output:
    for line in source:
        if line[0].isdigit():
            # Erase the first vertex's nonnegative product multipliers.
            fields = line.split()
            print(*fields[:2], *(["0"] * (len(fields) - 2)), file=output)
            break
        output.write(line)
    output.write(source.read())

(target / "coarse.txt").write_text("L\n", encoding="ascii")
(target / "missing-subtree.txt").write_text("S\n", encoding="ascii")
