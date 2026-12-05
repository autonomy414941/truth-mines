"""Read the answers of the program fixed_complex_homology (standard library only).

The program answers for every complex either one line "ID OK" (no reduced homology) or up to
three lines "ID CYCLE D COUNT S1 S2 ...": for the lowest number D of vertices with a cycle of
D-sets that is no boundary, the COUNT sets of the support of such a cycle, as bit masks of
vertices. The numbers are written with the digits 0 to 9 alone. The callers give every
complex a different ID. read() accepts only a text of this form that answers every complex
and repeats no line.
"""


def number(word):
    if not (word.isascii() and word.isdigit()):
        raise ValueError("an answer of the homology program has an unknown form")
    return int(word)


def read(text, vertices):
    """vertices: for every ID that was asked, the number of vertices of its complex.
    Returns for every ID the list of its cycles, each as (D, [S1, S2, ...]); the list is
    empty when the complex has no reduced homology."""
    answers = {}
    acyclic = set()
    for line in text.splitlines():
        fields = line.split()
        if len(fields) < 2 or fields[0] not in vertices:
            raise ValueError("an answer of the homology program is for no complex that was asked")
        ident = fields[0]
        if fields[1] == "OK":
            if len(fields) != 2 or ident in answers:
                raise ValueError("the homology program answered twice for one complex")
            acyclic.add(ident)
            answers[ident] = []
            continue
        if fields[1] != "CYCLE" or len(fields) < 5 or ident in acyclic:
            raise ValueError("an answer of the homology program has an unknown form")
        size, count = number(fields[2]), number(fields[3])
        sets = [number(word) for word in fields[4:]]
        cycles = answers.setdefault(ident, [])
        if (count != len(sets) or len(set(sets)) != count or len(cycles) >= 3
                or (size, sets) in cycles
                or any(size != other for other, _ in cycles)
                or any(not 0 <= s < 1 << vertices[ident] or bin(s).count("1") != size
                       for s in sets)):
            raise ValueError("a cycle of the homology program does not fit its complex")
        cycles.append((size, sets))
    if set(answers) != set(vertices):
        raise ValueError("the homology program did not answer for every complex")
    return answers
